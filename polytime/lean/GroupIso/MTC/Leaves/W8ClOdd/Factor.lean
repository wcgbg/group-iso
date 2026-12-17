import GroupIso.MTC.Leaves.W7.SQPairMath
import GroupIso.MTC.Leaves.W8ClOdd.FormMath

/-!
# The involution on a fixed factor

For `GroupIso.W8ClOdd.starq_fixed_odd` (`lem:semisimple-quotient`, `linear:represented-algebra-outputs`): if `τ(e_j) = e_j`, then `τ`
restricts to an
involution `τ_j` of the factor `S = Mat(a_j, K_j)` (`tauJ`, `tauJ_invol`), and the component `j`
of `τ(y)` is `τ_j(y_j)` (`tau_apply_self`).

* `tau_single`: `τ` maps `S` (embedded at `j`) into itself.
* `tau_embJ_apply_ne`: for a unit `u` with identity components outside `j`, `τ(u)` also has
  identity components outside `j`.

All proved. Copied from `GroupIso.W8MTC` (`MTC/Leaves/W8/SQFactor.lean`, key MTC, wave 8, not
merged when this file was written).
-/

namespace GroupIso.W8ClOdd

open GroupIso.MTC.Leaves GroupIso.W7MTC

variable {x : StarQInst} {τ : x.Target →+ x.Target} (j : Fin x.Q.t)

/-- The restriction `τ_j(M) = τ(M at j)_j` of `τ` to the factor `j`. -/
noncomputable def tauJ (τ : x.Target →+ x.Target) (j : Fin x.Q.t) :
    Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K →+
      Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K where
  toFun M := τ (Pi.single j M) j
  map_zero' := by simp
  map_add' M N := by simp [Pi.single_add]

theorem tauJ_apply (M : Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K) :
    tauJ τ j M = τ (Pi.single j M) j := rfl

variable (hτ : x.InvOK τ) {j} (hj : τ (eP x (· = j)) = eP x (· = j))
include hτ hj

omit hτ hj in
theorem eP_eq_single' : eP x (· = j) = Pi.single j 1 := by
  classical
  funext k
  by_cases hk : k = j
  · subst hk; rw [eP_apply_pos (A := fun k' => k' = k) rfl, Pi.single_eq_same]
  · rw [eP_apply_neg (A := fun k' => k' = j) hk, Pi.single_eq_of_ne hk]

/-- `τ` maps the factor `j` into itself. -/
theorem tau_single (M : Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K) :
    τ (Pi.single j M) = Pi.single j (tauJ τ j M) := by
  classical
  have h1 : (Pi.single j M : x.Target) = eP x (· = j) * Pi.single j M := by
    rw [eP_eq_single', ← Pi.single_mul, one_mul]
  have h2 : τ (Pi.single j M) = τ (Pi.single j M) * eP x (· = j) := by
    conv_lhs => rw [h1]
    rw [hτ.2.2.1, hj]
  funext k
  by_cases hk : k = j
  · subst hk; rw [Pi.single_eq_same]; rfl
  · rw [Pi.single_eq_of_ne hk, h2, mul_eP_apply]
    simp [hk]

/-- `τ_j` is an involution of `Mat(a_j, K_j)`. -/
theorem tauJ_invol : IsInvol (tauJ τ j) where
  one := by
    rw [tauJ_apply, ← eP_eq_single', hj]
    exact eP_apply_pos (A := fun k => k = j) rfl
  mul M N := by
    rw [tauJ_apply, Pi.single_mul, hτ.2.2.1, tau_single hτ hj, tau_single hτ hj,
      ← Pi.single_mul, Pi.single_eq_same]
  invol M := by
    rw [tauJ_apply, ← tau_single hτ hj, hτ.2.2.2, Pi.single_eq_same]

/-- **The component `j` of `τ(y)` is `τ_j(y_j)`.** -/
theorem tau_apply_self (y : x.Target) : τ y j = tauJ τ j (y j) := by
  classical
  refine tau_agree hτ (fun k => k = j) hj (fun k hk => ?_) j rfl
  subst hk; rw [Pi.single_eq_same]

/-- For a unit with identity components outside `j`, `τ(u)` has identity components outside `j`. -/
theorem tau_embJ_apply_ne {u : x.Targetˣ} (hu : SuppIn u (· = j)) {k : Fin x.Q.t} (hk : k ≠ j) :
    τ (u : x.Target) k = 1 := by
  classical
  rw [val_of_supp hu, map_add, map_sub, hτ.2.1, hτ.2.2.1, hj, Pi.add_apply, Pi.sub_apply,
    Pi.one_apply, mul_eP_apply, eP_apply]
  simp [hk]

end GroupIso.W8ClOdd
