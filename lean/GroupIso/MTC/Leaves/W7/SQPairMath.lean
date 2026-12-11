import GroupIso.MTC.Leaves.W7.SQOrbit

/-!
# The unitary group on an exchanged pair of factors

For `GroupIso.MTC.Leaves.starq_semisimple` (`lem:semisimple-quotient`): if `τ` exchanges the factors
`S_1` (index `j`) and `S_2` (index `j'`), then
`U(S_1 × S_2) = {(a, φ(a⁻¹)) : a ∈ S_1^×}` with `φ` the restriction of `τ`.

* `embJ g`: the unit with component `g` at `j` and identity components elsewhere.
* `phiU g = embJ g · τ(embJ g⁻¹)`: the unitary unit `(g, φ(g⁻¹))`; `phiHom` is a group
  homomorphism (`phiU_mul`) into the unitary units (`phiU_unitary`).
* `eq_phiU`: every unitary unit with identity components outside `{j, j'}` is `phiU` of its
  component at `j`.
* `pair_solution`: `w = e_j h̄ + (1 - e_j)` solves `τ(w) w = h̄` on `{j, j'}`.

All proved.
-/

namespace GroupIso.W7MTC

open GroupIso.MTC.Leaves

noncomputable section

variable {x : StarQInst} {τ : x.Target →+ x.Target} (hτ : x.InvOK τ)

/-! ### `τ` on units -/

/-- `τ` maps units to units, reversing products. -/
def tauU (v : x.Targetˣ) : x.Targetˣ where
  val := τ v
  inv := τ ↑v⁻¹
  val_inv := by rw [← hτ.2.2.1, v.inv_mul, hτ.2.1]
  inv_val := by rw [← hτ.2.2.1, v.mul_inv, hτ.2.1]

theorem tauU_val (v : x.Targetˣ) : (tauU hτ v : x.Target) = τ v := rfl

theorem tauU_mul (v w : x.Targetˣ) : tauU hτ (v * w) = tauU hτ w * tauU hτ v :=
  Units.ext (by rw [tauU_val, Units.val_mul, hτ.2.2.1]; rfl)

theorem tauU_inv (v : x.Targetˣ) : tauU hτ v⁻¹ = (tauU hτ v)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← tauU_mul, mul_inv_cancel]
  exact Units.ext hτ.2.1

theorem tauU_tauU (v : x.Targetˣ) : tauU hτ (tauU hτ v) = v :=
  Units.ext (hτ.2.2.2 v)

/-! ### Supports -/

/-- `v` has identity components outside `S`. -/
def SuppIn (v : x.Targetˣ) (S : Fin x.Q.t → Prop) : Prop := ∀ k, ¬S k → (v : x.Target) k = 1

theorem commute_of_supp {v w : x.Targetˣ} {S S' : Fin x.Q.t → Prop} (hv : SuppIn v S)
    (hw : SuppIn w S') (hSS' : ∀ k, S k → ¬S' k) : v * w = w * v := by
  refine Units.ext (funext fun k => ?_)
  simp only [Units.val_mul, Pi.mul_apply]
  by_cases hk : S k
  · rw [hw k (hSS' k hk), mul_one, one_mul]
  · rw [hv k hk, mul_one, one_mul]

theorem val_of_supp {v : x.Targetˣ} {S : Fin x.Q.t → Prop} (hv : SuppIn v S) :
    (v : x.Target) = eP x S * v + (1 - eP x S) := by
  classical
  funext k
  rw [Pi.add_apply, eP_mul_apply, Pi.sub_apply, Pi.one_apply, eP_apply]
  by_cases hk : S k
  · simp [hk]
  · simp [hk, hv k hk]

variable {j j' : Fin x.Q.t}

include hτ in
/-- `τ` moves the support from `j` to `j'`. -/
theorem supp_tauU (hjj : τ (eP x (· = j)) = eP x (· = j')) {v : x.Targetˣ}
    (hv : SuppIn v (· = j)) : SuppIn (tauU hτ v) (· = j') := by
  classical
  intro k hk
  rw [tauU_val, val_of_supp hv, map_add, map_sub, hτ.2.1, hτ.2.2.1, hjj, Pi.add_apply,
    Pi.sub_apply, Pi.one_apply, mul_eP_apply, eP_apply, ite_eq_right hk, ite_eq_right hk, zero_add, sub_zero]

/-! ### The embedding of the factor `j` and the map `φ` -/

variable (j)

/-- The component `j` of a unit. -/
def compU : x.Targetˣ →* (Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K)ˣ :=
  Units.map (Pi.evalMonoidHom _ j)

/-- The unit with component `g` at `j` and identity components elsewhere. -/
def embJ : (Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K)ˣ →* x.Targetˣ :=
  Units.map (MonoidHom.mulSingle
    (fun k : Fin x.Q.t => Matrix (Fin (x.Q.a k)) (Fin (x.Q.a k)) (x.Q.field x.p k).K) j)

variable {j}

theorem embJ_apply_self (g : (Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K)ˣ) :
    (embJ j g : x.Target) j = g := by
  simp [embJ]

theorem supp_embJ (g : (Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K)ˣ) :
    SuppIn (embJ j g) (· = j) := by
  intro k hk
  simp [embJ, Pi.mulSingle_eq_of_ne hk]

/-- `φ`: the unit `embJ g · τ(embJ g⁻¹)`, with components `g` at `j` and `φ(g⁻¹)` at `j'`. -/
def phiU (g : (Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K)ˣ) : x.Targetˣ :=
  embJ j g * tauU hτ (embJ j g⁻¹)

variable (hjj : τ (eP x (· = j)) = eP x (· = j')) (hne : j ≠ j')
include hjj hne

theorem phiU_mul (g g' : (Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K)ˣ) :
    phiU hτ (g * g') = phiU hτ g * phiU hτ g' := by
  unfold phiU
  rw [mul_inv_rev, map_mul, map_mul, tauU_mul, mul_assoc, mul_assoc]
  congr 1
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  exact (commute_of_supp (supp_embJ g') (supp_tauU hτ hjj (supp_embJ g⁻¹))
    fun k hk hk' => hne (hk.symm.trans hk'))

/-- `φ` as a group homomorphism. -/
def phiHom : (Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K)ˣ →* x.Targetˣ where
  toFun := phiU hτ
  map_one' := by
    unfold phiU
    rw [inv_one, map_one, one_mul]
    exact Units.ext hτ.2.1
  map_mul' := phiU_mul hτ hjj hne

theorem phiU_unitary (g : (Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K)ˣ) :
    tauU hτ (phiU hτ g) * phiU hτ g = 1 := by
  unfold phiU
  rw [tauU_mul, tauU_tauU, map_inv]
  have hc := commute_of_supp (supp_tauU hτ hjj (supp_embJ g)) (supp_embJ g)
    fun k hk hk' => hne (hk'.symm.trans hk)
  calc (embJ j g)⁻¹ * tauU hτ (embJ j g) * (embJ j g * tauU hτ (embJ j g)⁻¹)
      = (embJ j g)⁻¹ * (tauU hτ (embJ j g) * embJ j g) * tauU hτ (embJ j g)⁻¹ := by group
    _ = (embJ j g)⁻¹ * (embJ j g * tauU hτ (embJ j g)) * tauU hτ (embJ j g)⁻¹ := by rw [hc]
    _ = tauU hτ (embJ j g) * tauU hτ (embJ j g)⁻¹ := by group
    _ = 1 := by rw [tauU_inv, mul_inv_cancel]

omit hne in
theorem supp_phiU (g : (Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K)ˣ) :
    SuppIn (phiU hτ g) (fun k => k = j ∨ k = j') := by
  intro k hk
  push Not at hk
  unfold phiU
  rw [Units.val_mul, Pi.mul_apply, supp_embJ g k hk.1, supp_tauU hτ hjj (supp_embJ g⁻¹) k hk.2,
    mul_one]

theorem phiU_apply_self (g : (Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K)ˣ) :
    (phiU hτ g : x.Target) j = g := by
  unfold phiU
  rw [Units.val_mul, Pi.mul_apply, embJ_apply_self, supp_tauU hτ hjj (supp_embJ g⁻¹) j hne,
    mul_one]

/-- **A unitary unit on `{j, j'}` is `φ` of its component at `j`.** -/
theorem eq_phiU (u : x.Targetˣ) (hu : tauU hτ u * u = 1)
    (hsupp : SuppIn u (fun k => k = j ∨ k = j')) : u = phiU hτ (compU j u) := by
  classical
  set v := (phiU hτ (compU j u))⁻¹ * u with hv
  suffices h : v = 1 by
    rw [hv, inv_mul_eq_one] at h
    exact h.symm
  have hvu : tauU hτ v * v = 1 := by
    rw [hv, tauU_mul, tauU_inv]
    have h1 := phiU_unitary hτ hjj hne (compU j u)
    calc tauU hτ u * (tauU hτ (phiU hτ (compU j u)))⁻¹ * ((phiU hτ (compU j u))⁻¹ * u)
        = tauU hτ u * ((phiU hτ (compU j u) * tauU hτ (phiU hτ (compU j u))))⁻¹ * u := by group
      _ = tauU hτ u * u := by
          rw [show phiU hτ (compU j u) * tauU hτ (phiU hτ (compU j u)) = 1 by
            rw [eq_inv_of_mul_eq_one_left h1, mul_inv_cancel], inv_one, mul_one]
      _ = 1 := hu
  have hinvΦ : ((phiU hτ (compU j u))⁻¹ : x.Targetˣ) = phiU hτ (compU j u)⁻¹ :=
    ((phiHom hτ hjj hne).map_inv _).symm
  have hvj : (v : x.Target) j = 1 := by
    rw [hv, hinvΦ, Units.val_mul, Pi.mul_apply, phiU_apply_self hτ hjj hne]
    exact (compU j u).inv_mul
  have hvsupp : SuppIn v (· = j') := by
    intro k hk
    by_cases hkj : k = j
    · rw [hkj]; exact hvj
    · rw [hv, hinvΦ, Units.val_mul, Pi.mul_apply, hsupp k (by tauto), mul_one]
      exact supp_phiU hτ hjj _ k (by tauto)
  -- `τ(v) = v⁻¹` has component `1` at `j`, so `v` has component `1` at `j'`
  have hjj' : τ (eP x (· = j')) = eP x (· = j) := by rw [← hjj, hτ.2.2.2]
  have htv : SuppIn (tauU hτ v) (· = j) := supp_tauU hτ hjj' hvsupp
  have hinv : tauU hτ v = v⁻¹ := eq_inv_of_mul_eq_one_left hvu
  have htv1 : tauU hτ v = 1 := by
    refine Units.ext (funext fun k' => ?_)
    by_cases hk' : k' = j
    · subst hk'
      rw [hinv, Units.val_one, Pi.one_apply]
      have := congrFun v.inv_mul k'
      rw [Pi.mul_apply, hvj, mul_one] at this
      exact this
    · exact htv k' hk'
  rw [← tauU_tauU hτ v, htv1]
  exact Units.ext hτ.2.1

/-- The component of `φ(g)` at `j'` is `τ(g⁻¹ at j)` there. -/
theorem phiU_apply_j' (g : (Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K)ˣ) :
    (phiU hτ g : x.Target) j' = τ (Pi.single j (↑g⁻¹ : Matrix _ _ _)) j' := by
  classical
  have hval : ((embJ j g⁻¹ : x.Targetˣ) : x.Target) =
      Pi.single j (↑g⁻¹ : Matrix _ _ _) + (1 - eP x (· = j)) := by
    funext k
    rw [Pi.add_apply, Pi.sub_apply, Pi.one_apply, eP_apply]
    by_cases hk : k = j
    · subst hk; rw [embJ_apply_self, Pi.single_eq_same]; simp
    · rw [supp_embJ _ k hk, Pi.single_eq_of_ne hk]; simp [hk]
  unfold phiU
  rw [Units.val_mul, Pi.mul_apply, supp_embJ g j' (Ne.symm hne), one_mul, tauU_val, hval,
    map_add, map_sub, hτ.2.1, hjj, Pi.add_apply, Pi.sub_apply, Pi.one_apply,
    eP_apply_pos (A := fun k => k = j') rfl, sub_self, add_zero]

omit hne in
/-- `w = e_j h̄ + (1 - e_j)` is a unit when `h̄` is. -/
theorem pair_isUnit {H : x.Target} (hH : IsUnit H) :
    IsUnit (eP x (· = j) * H + (1 - eP x (· = j))) := by
  classical
  refine Pi.isUnit_iff.2 fun k => ?_
  rw [Pi.add_apply, eP_mul_apply, Pi.sub_apply, Pi.one_apply, eP_apply]
  by_cases hk : k = j
  · subst hk
    simp only [ite_true, sub_self, add_zero]
    exact Pi.isUnit_iff.1 hH k
  · simp only [hk, ite_false, sub_zero, zero_add]
    exact isUnit_one

include hτ in
/-- **`(h_1, 1)` solves the equation on the pair** (`lem:semisimple-quotient`): `w = e_j h̄ + (1 - e_j)`
has `τ(w) w = h̄` in the components `j` and `j'`. -/
theorem pair_solution {H : x.Target} (hH : τ H = H) (k : Fin x.Q.t) (hk : k = j ∨ k = j') :
    (τ (eP x (· = j) * H + (1 - eP x (· = j))) * (eP x (· = j) * H + (1 - eP x (· = j)))) k =
      H k := by
  classical
  rw [map_add, map_sub, hτ.2.2.1, hτ.2.1, hH, hjj, Pi.mul_apply, Pi.add_apply, Pi.add_apply,
    mul_eP_apply, eP_mul_apply, Pi.sub_apply, Pi.sub_apply, Pi.one_apply, eP_apply, eP_apply]
  rcases hk with rfl | rfl
  · simp [hne]
  · simp [Ne.symm hne]

end

end GroupIso.W7MTC
