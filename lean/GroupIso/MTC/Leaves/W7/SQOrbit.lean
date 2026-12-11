import GroupIso.MTC.Leaves.W7.SQTau

/-!
# The semisimple step on one orbit of factors

For `GroupIso.MTC.Leaves.starq_semisimple` (`lem:semisimple-quotient`): "It permutes the
simple factors in orbits of size one or two. Both tasks can therefore be performed separately on
these orbits", and "combine the solutions from all factor orbits … Embed each orbit's group
generators with identity components on the other orbits".

* `OrbSpec x O out`: the specification of the semisimple step on the factors `k ∈ O` (an orbit):
  a unit solving `τ(w) w = h̄` on the components in `O`, or `none` when no unit does; and units
  with identity components outside `O` generating the unitary units with identity components
  outside `O`.
* `uRestr u A`: the unit with the components of `u` on `A` and identity components elsewhere;
  `uRestr_unitary`: it is unitary when `u` is and `e_A` is `τ`-stable.
* `tau_agree`: on a `τ`-stable set of factors, the components of `τ(y)` depend only on those of
  `y`.
* `tau_eP_inv`: `e_A` is `τ`-stable when `A` is stable under the orbit partner `piL`.

All proved.
-/

namespace GroupIso.W7MTC

open GroupIso.MTC.Leaves GroupIso.W8ClOdd

variable (x : StarQInst)

/-- **The semisimple step on an orbit `O` of factors** (`lem:semisimple-quotient`): a unit solving
`τ(w) w = h̄` on the components in `O` (or `none` when no unit does), and units with identity
components outside `O` that generate the unitary units with identity components outside `O`. -/
def OrbSpec (O : List ℕ) (out : StarQOut) : Prop :=
  ∀ τ, x.InvOK τ →
    (match out.1 with
      | none => ¬∃ y : x.Targetˣ, ∀ k : Fin x.Q.t, (k : ℕ) ∈ O →
          (τ (y : x.Target) * y) k = x.decT x.h k
      | some w => IsUnit (x.decT w) ∧
          ∀ k : Fin x.Q.t, (k : ℕ) ∈ O → (τ (x.decT w) * x.decT w) k = x.decT x.h k) ∧
    ∃ us : List x.Targetˣ,
      List.Forall₂ (fun (l : List FMat) (u : x.Targetˣ) => x.decT l = u) out.2 us ∧
      (∀ u ∈ us, τ u * u = 1 ∧ ∀ k : Fin x.Q.t, (k : ℕ) ∉ O → (u : x.Target) k = 1) ∧
      ∀ u : x.Targetˣ, τ u * u = 1 → (∀ k : Fin x.Q.t, (k : ℕ) ∉ O → (u : x.Target) k = 1) →
        u ∈ Subgroup.closure {v | v ∈ us}

variable {x}

/-! ### Restriction of a unit to a set of factors -/

open Classical in
/-- The unit with the components of `u` on `A` and identity components elsewhere. -/
noncomputable def uRestr (u : x.Targetˣ) (A : Fin x.Q.t → Prop) : x.Targetˣ where
  val := fun k => if A k then (u : x.Target) k else 1
  inv := fun k => if A k then (↑u⁻¹ : x.Target) k else 1
  val_inv := by
    funext k
    simp only [Pi.mul_apply, Pi.one_apply]
    split_ifs
    · exact congrFun u.mul_inv k
    · exact one_mul 1
  inv_val := by
    funext k
    simp only [Pi.mul_apply, Pi.one_apply]
    split_ifs
    · exact congrFun u.inv_mul k
    · exact one_mul 1

theorem uRestr_apply (u : x.Targetˣ) (A : Fin x.Q.t → Prop) (k : Fin x.Q.t) [Decidable (A k)] :
    (uRestr u A : x.Target) k = if A k then (u : x.Target) k else 1 := by
  unfold uRestr; simp only; congr

theorem uRestr_apply_pos (u : x.Targetˣ) {A : Fin x.Q.t → Prop} {k : Fin x.Q.t} (h : A k) :
    (uRestr u A : x.Target) k = (u : x.Target) k := by
  classical rw [uRestr_apply, ite_eq_left h]

theorem uRestr_apply_neg (u : x.Targetˣ) {A : Fin x.Q.t → Prop} {k : Fin x.Q.t} (h : ¬A k) :
    (uRestr u A : x.Target) k = 1 := by
  classical rw [uRestr_apply, ite_eq_right h]

theorem uRestr_true (u : x.Targetˣ) (A : Fin x.Q.t → Prop) (h : ∀ k, A k) : uRestr u A = u :=
  Units.ext (funext fun k => uRestr_apply_pos u (h k))

theorem uRestr_false (u : x.Targetˣ) (A : Fin x.Q.t → Prop) (h : ∀ k, ¬A k) : uRestr u A = 1 :=
  Units.ext (funext fun k => uRestr_apply_neg u (h k))

theorem uRestr_or (u : x.Targetˣ) (A B C : Fin x.Q.t → Prop) (hC : ∀ k, C k ↔ A k ∨ B k)
    (hAB : ∀ k, A k → ¬B k) : uRestr u C = uRestr u A * uRestr u B := by
  classical
  refine Units.ext (funext fun k => ?_)
  rw [Units.val_mul, Pi.mul_apply, uRestr_apply, uRestr_apply, uRestr_apply]
  by_cases hA : A k
  · rw [ite_eq_left ((hC k).2 (Or.inl hA)), ite_eq_left hA, ite_eq_right (hAB k hA), mul_one]
  · by_cases hB : B k
    · rw [ite_eq_left ((hC k).2 (Or.inr hB)), ite_eq_right hA, ite_eq_left hB, one_mul]
    · rw [ite_eq_right (fun h => ((hC k).1 h).elim hA hB), ite_eq_right hA, ite_eq_right hB, one_mul]

theorem uRestr_val (u : x.Targetˣ) (A : Fin x.Q.t → Prop) :
    (uRestr u A : x.Target) = eP x A * u + (1 - eP x A) := by
  classical
  funext k
  rw [uRestr_apply, Pi.add_apply, eP_mul_apply, Pi.sub_apply, Pi.one_apply, eP_apply]
  split_ifs <;> simp

theorem central_idem_mul {R : Type*} [Ring R] {e : R} (he : e * e = e) (hc : ∀ y, e * y = y * e)
    (a b : R) : (e * a + (1 - e)) * (e * b + (1 - e)) = e * (a * b) + (1 - e) := by
  have k1 : e * a * e = e * a := by rw [mul_assoc, ← hc a, ← mul_assoc, he]
  have k2 : e * a * e * b = e * (a * b) := by rw [k1, mul_assoc]
  calc (e * a + (1 - e)) * (e * b + (1 - e))
      = e * a * e * b + (e * a - e * a * e) + (e * b - e * e * b) + (1 - e - e + e * e) := by
        noncomm_ring
    _ = e * (a * b) + (1 - e) := by rw [k2, k1, he]; abel

variable {τ : x.Target →+ x.Target} (hτ : x.InvOK τ)
include hτ

/-- **The restriction of a unitary unit to a `τ`-stable set of factors is unitary.** -/
theorem uRestr_unitary (u : x.Targetˣ) (hu : τ u * u = 1) (A : Fin x.Q.t → Prop)
    (hA : τ (eP x A) = eP x A) : τ (uRestr u A) * uRestr u A = 1 := by
  rw [uRestr_val, map_add, map_sub, hτ.2.1, hτ.2.2.1, hA]
  have he : eP x A * eP x A = eP x A := by rw [eP_mul_eP]; exact eP_congr fun k => and_self_iff
  rw [← eP_comm A (τ (u : x.Target)), central_idem_mul he (eP_comm A)]
  rw [hu, mul_one, add_sub_cancel]

/-- **On a `τ`-stable set of factors, `τ(y)` depends only on the components of `y` there.** -/
theorem tau_agree (A : Fin x.Q.t → Prop) (hA : τ (eP x A) = eP x A) {y z : x.Target}
    (hyz : ∀ k, A k → y k = z k) (k : Fin x.Q.t) (hk : A k) : τ y k = τ z k := by
  classical
  have h1 : eP x A * y = eP x A * z := funext fun k' => by
    rw [eP_mul_apply, eP_mul_apply]
    split_ifs with h
    · exact hyz k' h
    · rfl
  have h2 : τ y * eP x A = τ z * eP x A := by
    rw [← hA, ← hτ.2.2.1, ← hτ.2.2.1, h1]
  have := congrFun h2 k
  rw [mul_eP_apply, mul_eP_apply, ite_eq_left hk, ite_eq_left hk] at this
  exact this

omit hτ in
/-- `e_A` as a sum of the identities of the factors in `A`. -/
theorem eP_eq_sum (A : Fin x.Q.t → Prop) [DecidablePred A] :
    eP x A = ∑ k ∈ Finset.univ.filter A, eP x (· = k) := by
  funext k'
  rw [Finset.sum_apply]
  by_cases h : A k'
  · rw [eP_apply_pos h, Finset.sum_eq_single k']
    · exact (eP_apply_pos rfl).symm
    · intro b _ hb; exact eP_apply_neg (fun h' => hb h'.symm)
    · intro hk; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) hk
  · rw [eP_apply_neg h]
    refine (Finset.sum_eq_zero fun b hb => eP_apply_neg fun h' => ?_).symm
    rw [h'] at h
    exact h (Finset.mem_filter.1 hb).2

variable (hx : SValid x)
include hx

/-- **`e_A` is `τ`-stable when `A` is stable under the orbit partner.** -/
theorem tau_eP_inv_g (A : Fin x.Q.t → Prop)
    (hA : ∀ k k' : Fin x.Q.t, (k' : ℕ) = piL x k → A k → A k') :
    τ (eP x A) = eP x A := by
  classical
  let π : Fin x.Q.t → Fin x.Q.t := fun k => ⟨piL x k, (tau_eP_piL_g hx hτ k).1⟩
  have hππ : ∀ k, π (π k) = k := fun k => Fin.ext (piL_piL_g hx hτ k)
  rw [eP_eq_sum, map_sum]
  simp_rw [fun k => (tau_eP_piL_g hx hτ k).2]
  refine Finset.sum_nbij' π π (fun k hk => ?_) (fun k hk => ?_) (fun k _ => hππ k)
    (fun k _ => hππ k) (fun k _ => rfl)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hA k _ rfl (Finset.mem_filter.1 hk).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hA k _ rfl (Finset.mem_filter.1 hk).2⟩

omit hx in
/-- **`e_A` is `τ`-stable when `A` is stable under the orbit partner** (characteristic two). -/
theorem tau_eP_inv (hx : x.Valid) (A : Fin x.Q.t → Prop)
    (hA : ∀ k k' : Fin x.Q.t, (k' : ℕ) = piL x k → A k → A k') :
    τ (eP x A) = eP x A :=
  tau_eP_inv_g hτ (SValid.of_valid hx) A hA

end GroupIso.W7MTC
