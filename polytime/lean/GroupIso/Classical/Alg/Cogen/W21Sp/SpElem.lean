import GroupIso.Classical.Alg.Cogen.W21Sp.SpSep
import GroupIso.Classical.Alg.Cogen.W21Sp.SpDual
import GroupIso.Classical.Alg.Cogen.W20.SqDualT
import GroupIso.Classical.CharTwo.Squares

/-!
# The square of a symplectic factor: `𝒜₀` inside `A_ρ`

A helper for `W21CogenSp.envCover0_spSquare` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:binary-images`), namespace
`GroupIso.W21CogenSp`. For the square component `V ⊗_{F_2} V` of a symplectic factor (instance
`sqJ I a false 0 0`, field data `SpSq`, `p = 2`), split into the untwisted square `T = T_0`
(`X ↦ g X gᵀ`, `g ∈ Sp(B)`) and the twisted products `T_j`:

* every `x ∈ F_2[D]` acts on `T` through `End_C(T)` (`actTL_mem_spComm`, `family:sp-square`) and on
  the invariant tensor `ω` by its augmentation (`actT0_omega`);
* `exists_liftB0`: every `b ∈ 𝒜₀ = {b ∈ End_C(T) : b ω = 0}` is the action on `T` of some
  `x ∈ F_2[D]` acting as `0` on the twisted products: `𝒜₀` lies in the prime-field enveloping
  algebra of `T` (the second clause of `family:sp-square`,
  `Classical.family_sp_square`), and the separating element `exists_xS` kills the twisted
  products. "The right ideal `e𝒜` is unchanged by prime-field restriction" (`family:binary-images`);
* `elemOf_decompS`: every element of `A_ρ` is `ε(x) e + lift(x|_T - ε(x)) + x (1 - e)`
  (`ε` the augmentation, `e` the idempotent of `T`): `A_ρ = F_2 e ⊕ 𝒜₀ ⊕ A_ρ (1 - e)`, the algebra
  `F_2 I + J` of `family:binary-images` with one common scalar character;
* `fixed_lift_zero`: a fixed vector of `D(A_ρ)` vanishes on the lift of `𝒜₀`;
  `fixed_of_lift_zero`: a vector of `D(A_ρ)` vanishing on the lift of `𝒜₀` and killed by `1 - e` is
  fixed (the common trivial-type socle, `family:binary-images`).

All proved; the cited inputs are those of `family:sp-square` (`Cited.dipperDotyHu_sp_schurWeyl_two`,
`Cited.steinberg_spSquare_twist_disjoint`, `Cited.steinberg_leviSquare_disjoint`) and of
`SpSep.lean`.
-/

namespace GroupIso.W21CogenSp

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL GroupIso.Classical.P6bC2Sq

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {L : Type} [Field L] [Fintype L]
  [CharP L I.p]

local notation "𝒥" => sqJ I a false 0 0

variable (hp : I.p = 2) (S : SpSq I a L)

/-! ### Wrappers for the data `S` -/

theorem omega_ne_zeroS : omegaMat S.B ≠ 0 :=
  @omega_ne_zero L _ S.m S.B S.hB (by have := S.hm; omega)

theorem mul_mem_b0S {b c : Module.End L (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)}
    (hb : b ∈ spB0 S.B) (hc : c ∈ spComm S.B) (hcω : c (omegaMat S.B) ∈ L ∙ omegaMat S.B) :
    b * c ∈ spB0 S.B :=
  @mul_mem_b0 L _ S.m S.B b c hb hc hcω

theorem one_mem_spComm (B : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) :
    (1 : Module.End L (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)) ∈ spComm B :=
  fun s _ => by rw [one_mul, mul_one]

/-! ### Elements of `A_ρ` -/

/-- **Elements are determined by their actions on the twisted products.** -/
theorem elemOf_eqS {x y : kD 𝒥}
    (h : ∀ (j : Fin S.f) (Y : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L),
      actT S.ρ false j x Y = actT S.ρ false j y Y) :
    elemOf x = elemOf y :=
  Subtype.ext (toLin'_eq_of_actT S.hf S.ρ S.hU S.hint x y h)

/-- The action of `g` on `T` is `X ↦ g X gᵀ`. -/
theorem actTL_of (g : (𝒥).grp) :
    actTL S.ρ false 0 (MonoidAlgebra.of _ _ g) = sqRep (spG S.B) ⟨S.ρ g, S.hmem g⟩ := by
  refine LinearMap.ext fun Y => ?_
  rw [actTL_apply, actT_of]
  simp only [pow_zero, pow_one, rhoM, Bool.false_eq_true, ↓reduceIte]
  rfl

include hp in
/-- **Every element acts on `T` through `End_C(T)`** (`family:sp-square`). -/
theorem actTL_mem_spComm (x : kD 𝒥) : actTL S.ρ false 0 x ∈ spComm S.B := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [actTL_of]
    have hR : sqRep (spG S.B) ⟨S.ρ g, S.hmem g⟩ ∈ GroupIso.Classical.envAlg (sqRep (spG S.B)) :=
      Submodule.subset_span ⟨_, rfl⟩
    have hB := S.hB
    have h2 : CharP L 2 := charP_two_of hp
    exact sp_envAlg_le hB hR
  | add x y hx hy =>
    have e : actTL S.ρ false 0 (x + y) = actTL S.ρ false 0 x + actTL S.ρ false 0 y :=
      LinearMap.ext fun Y => actT_add S.ρ 0 x y Y
    rw [e]
    exact add_mem hx hy
  | smul r x hx =>
    have e : actTL S.ρ false 0 (r • x) = cL (p := I.p) (L := L) r • actTL S.ρ false 0 x :=
      LinearMap.ext fun Y => actT_smul S.ρ 0 r x Y
    rw [e]
    exact Submodule.smul_mem _ _ hx

/-- The augmentation of `x ∈ F_p[D]`. -/
noncomputable def augF (x : kD 𝒥) : ZMod I.p := x.coeff.sum fun _ r => r

theorem augF_of (g : (𝒥).grp) : augF (MonoidAlgebra.of (ZMod I.p) _ g) = 1 := by
  simp [augF, MonoidAlgebra.of_apply]

theorem augF_add (x y : kD 𝒥) : augF (x + y) = augF x + augF y := by
  unfold augF
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> intros <;> simp

theorem augF_smul (r : ZMod I.p) (x : kD 𝒥) : augF (r • x) = r * augF x := by
  unfold augF
  rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  rfl

/-- **`x` acts on the invariant tensor `ω` by its augmentation.** -/
theorem actT0_omega (x : kD 𝒥) :
    actT S.ρ false 0 x (omegaMat S.B) = cL (p := I.p) (L := L) (augF x) • omegaMat S.B := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [← actTL_apply, actTL_of, augF_of, map_one, one_smul]
    exact sqRep_spG_omega S.hB.2.2 ⟨S.ρ g, S.hmem g⟩
  | add x y hx hy => rw [actT_add, hx, hy, augF_add, map_add, add_smul]
  | smul r x hx => rw [actT_smul, hx, augF_smul, map_mul, mul_smul]

theorem augF_eq_of {x y : kD 𝒥}
    (h : actT S.ρ false 0 x (omegaMat S.B) = actT S.ρ false 0 y (omegaMat S.B)) :
    augF x = augF y := by
  rw [actT0_omega, actT0_omega] at h
  have h2 : cL (p := I.p) (L := L) (augF x) = cL (p := I.p) (L := L) (augF y) := by
    by_contra hne
    have h3 : (cL (p := I.p) (L := L) (augF x) - cL (p := I.p) (L := L) (augF y)) •
        omegaMat S.B = 0 := by rw [sub_smul, h, sub_self]
    exact omega_ne_zeroS S ((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne))
  exact (cL (p := I.p) (L := L)).injective h2

include S in
theorem augF_mul_of (x : kD 𝒥) (g : (𝒥).grp) :
    augF (x * MonoidAlgebra.of (ZMod I.p) _ g) = augF x := by
  refine augF_eq_of S ?_
  rw [actT_mul, actT0_omega, augF_of, map_one, one_smul]

/-! ### The separating idempotent and the lift of `𝒜₀` -/

/-- An element of `F_2[D]` acting as `1` on `T` and as `0` on the twisted products. -/
noncomputable def xS : kD 𝒥 := Classical.choose (exists_xS hp S)

theorem xS_spec (j : Fin S.f) (Y : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) :
    actT S.ρ false j (xS hp S) Y = if (j : ℕ) = 0 then Y else 0 :=
  Classical.choose_spec (exists_xS hp S) j Y

/-- The idempotent of `A_ρ` acting as `1` on `T` and as `0` on the twisted products. -/
noncomputable def eS : envAlg 𝒥 := elemOf (xS hp S)

/-- Every element of the prime-field enveloping algebra of `T` is the action of some `x`. -/
theorem exists_of_envFp {e : Module.End L (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)}
    (he : e ∈ envFp (sqRep (spG S.B))) :
    ∃ x : kD 𝒥, ∀ Y, actT S.ρ false 0 x Y = e Y := by
  induction he using AddSubgroup.closure_induction with
  | mem e he =>
    obtain ⟨⟨h, hh⟩, rfl⟩ := he
    obtain ⟨g, hg⟩ := S.hsurj h hh
    refine ⟨MonoidAlgebra.of _ _ g, fun Y => ?_⟩
    rw [← actTL_apply, actTL_of]
    congr 2
    exact Subtype.ext hg
  | zero => exact ⟨0, fun Y => by unfold actT; simp⟩
  | add e e' _ _ he he' =>
    obtain ⟨x, hx⟩ := he
    obtain ⟨x', hx'⟩ := he'
    exact ⟨x + x', fun Y => by rw [actT_add, hx, hx', LinearMap.add_apply]⟩
  | neg e _ he =>
    obtain ⟨x, hx⟩ := he
    refine ⟨(-1 : ZMod I.p) • x, fun Y => ?_⟩
    rw [actT_smul, hx, map_neg, map_one, neg_one_smul, LinearMap.neg_apply]

include hp in
/-- **`𝒜₀` lies in the prime-field enveloping algebra of `T`** (`family:sp-square`). -/
theorem exists_x0 {b : Module.End L (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)}
    (hb : b ∈ spB0 S.B) : ∃ x : kD 𝒥, ∀ Y, actT S.ρ false 0 x Y = b Y := by
  have henv := (@family_sp_square L _ _ (charP_two_of hp) S.m (by have := S.hm; omega) S.B
    S.hB).2
  refine exists_of_envFp S ?_
  rw [henv]
  exact AddSubgroup.mem_sup_right hb

include hp in
/-- **`𝒜₀` inside `A_ρ`**: every `b ∈ 𝒜₀` is the action on `T` of some `x ∈ F_2[D]` acting as `0`
on the twisted products. -/
theorem exists_liftB0 {b : Module.End L (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)}
    (hb : b ∈ spB0 S.B) :
    ∃ x : kD 𝒥, ∀ (j : Fin S.f) (Y : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L),
      actT S.ρ false j x Y = if (j : ℕ) = 0 then b Y else 0 := by
  obtain ⟨x, hx⟩ := exists_x0 hp S hb
  refine ⟨x * xS hp S, fun j Y => ?_⟩
  rw [actT_mul, xS_spec]
  split_ifs with h
  · have : j = ⟨0, S.hf1⟩ := Fin.ext h
    subst this
    exact hx Y
  · exact actT_zeroY S.ρ j x

/-- A lift of `b ∈ 𝒜₀` to `F_2[D]`. -/
noncomputable def liftX0 (b : spB0 S.B) : kD 𝒥 := Classical.choose (exists_liftB0 hp S b.2)

theorem liftX0_spec (b : spB0 S.B) (j : Fin S.f) (Y : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) :
    actT S.ρ false j (liftX0 hp S b) Y = if (j : ℕ) = 0 then (b : Module.End L _) Y else 0 :=
  Classical.choose_spec (exists_liftB0 hp S b.2) j Y

/-- **`𝒜₀` inside `A_ρ`**: `liftS b` acts as `b` on `T` and as `0` on the twisted products. -/
noncomputable def liftS (b : spB0 S.B) : envAlg 𝒥 := elemOf (liftX0 hp S b)

theorem liftS_add (b b' : spB0 S.B) : liftS hp S (b + b') = liftS hp S b + liftS hp S b' := by
  rw [liftS, liftS, liftS, ← elemOf_add]
  refine elemOf_eqS S fun j Y => ?_
  rw [actT_add, liftX0_spec, liftX0_spec, liftX0_spec]
  split_ifs <;> simp

theorem liftS_smulF (r : ZMod I.p) (b : spB0 S.B) :
    liftS hp S (cL (p := I.p) (L := L) r • b) = r • liftS hp S b := by
  rw [liftS, liftS, ← elemOf_smul]
  refine elemOf_eqS S fun j Y => ?_
  rw [actT_smul, liftX0_spec, liftX0_spec]
  split_ifs <;> simp

/-- `b` followed by the action of `x` on `T`, an element of `𝒜₀`. -/
noncomputable def mulS (b : spB0 S.B) (x : kD 𝒥) : spB0 S.B :=
  ⟨b.1 * actTL S.ρ false 0 x, mul_mem_b0S S b.2 (actTL_mem_spComm hp S x) (by
    change actT S.ρ false 0 x (omegaMat S.B) ∈ _
    rw [actT0_omega]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))⟩

theorem liftS_mul_elemOf (b : spB0 S.B) (x : kD 𝒥) :
    liftS hp S b * elemOf x = liftS hp S (mulS hp S b x) := by
  rw [liftS, liftS, ← elemOf_mul]
  refine elemOf_eqS S fun j Y => ?_
  rw [actT_mul, liftX0_spec, liftX0_spec]
  split_ifs with h
  · simp only [mulS, mul_apply_eq_comp, actTL_apply]
    rw [h]
  · rfl

theorem mulS_smul (c : L) (b : spB0 S.B) (x : kD 𝒥) :
    mulS hp S (c • b) x = c • mulS hp S b x := by
  apply Subtype.ext
  simp [mulS]

/-! ### The decomposition of `A_ρ` -/

/-- `x|_T - ε(x)`, an element of `𝒜₀`. -/
noncomputable def augPart (x : kD 𝒥) : spB0 S.B :=
  ⟨actTL S.ρ false 0 x - cL (p := I.p) (L := L) (augF x) • 1, by
    refine Submodule.mem_inf.2 ⟨sub_mem (actTL_mem_spComm hp S x)
      (Submodule.smul_mem _ _ (one_mem_spComm S S.B)), ?_⟩
    rw [LinearMap.mem_ker, LinearMap.applyₗ_apply_apply, LinearMap.sub_apply, actTL_apply, actT0_omega, LinearMap.smul_apply,
      one_apply_eq_self, sub_self]⟩

/-- **The decomposition `A_ρ = F_2 e ⊕ 𝒜₀ ⊕ A_ρ (1 - e)`**: `x` acts as `ε(x) e + lift(x|_T - ε(x))`
plus `x (1 - e)`. -/
theorem elemOf_decompS (x : kD 𝒥) :
    elemOf x = augF x • eS hp S + liftS hp S (augPart hp S x) + elemOf x * (1 - eS hp S) := by
  rw [eS, ← elemOf_one, ← elemOf_sub, ← elemOf_mul, liftS, ← elemOf_smul, ← elemOf_add,
    ← elemOf_add]
  refine elemOf_eqS S fun j Y => ?_
  rw [actT_add, actT_add, actT_smul, actT_mul, liftX0_spec, actT_sub, xS_spec, actT_one]
  split_ifs with h
  · have : j = ⟨0, S.hf1⟩ := Fin.ext h
    subst this
    simp only [augPart, LinearMap.sub_apply, actTL_apply, LinearMap.smul_apply,
      one_apply_eq_self, sub_self, actT_zeroY, add_zero]
    abel
  · simp only [smul_zero, zero_add, sub_zero]

/-- A fixed vector of `D(A_ρ)` satisfies `w(c x) = ε(x) w(c)`. -/
theorem fixed_mul {w : DualA 𝒥} (hw : ∀ g, σA 𝒥 g w = w) (c : envAlg 𝒥) (x : kD 𝒥) :
    w.toDual (c * elemOf x) = augF x * w.toDual c := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [elemOf_of, augF_of, one_mul]
    have := congrArg (fun w' : DualA 𝒥 => w'.toDual c) (hw g)
    simpa [σA_apply, DualReg.smul_apply] using this
  | add x y hx hy => rw [elemOf_add, mul_add, map_add, hx, hy, augF_add, add_mul]
  | smul r x hx => rw [elemOf_smul, mul_smul_comm, map_smul, hx, augF_smul, smul_eq_mul, mul_assoc]

include hp in
/-- **A fixed vector of `D(A_ρ)` vanishes on the lift of `𝒜₀`.** -/
theorem fixed_lift_zero {w : DualA 𝒥} (hw : ∀ g, σA 𝒥 g w = w) (b : spB0 S.B) :
    w.toDual (liftS hp S b) = 0 := by
  obtain ⟨x, hx⟩ := exists_x0 hp S b.2
  have e : liftS hp S b = eS hp S * elemOf x := by
    rw [liftS, eS, ← elemOf_mul]
    refine elemOf_eqS S fun j Y => ?_
    rw [actT_mul, liftX0_spec, xS_spec]
    split_ifs with h
    · have : j = ⟨0, S.hf1⟩ := Fin.ext h
      subst this
      exact (hx Y).symm
    · rfl
  have h0 : augF x = 0 := by
    have hb0 : (b : Module.End L _) (omegaMat S.B) = 0 := (Submodule.mem_inf.1 b.2).2
    have hz : actT S.ρ false 0 (0 : kD 𝒥) (omegaMat S.B) = 0 := by unfold actT; simp
    have h1 : actT S.ρ false 0 x (omegaMat S.B) = actT S.ρ false 0 0 (omegaMat S.B) := by
      rw [hx, hb0, hz]
    have := augF_eq_of S h1
    rwa [show augF (0 : kD 𝒥) = 0 by simp [augF]] at this
  rw [e, fixed_mul hw, h0, zero_mul]

include hp in
/-- **A vector of `D(A_ρ)` vanishing on the lift of `𝒜₀` and killed by `1 - e` is fixed.** -/
theorem fixed_of_lift_zero {w : DualA 𝒥} (h0 : ∀ b, w.toDual (liftS hp S b) = 0)
    (h1 : (1 - eS hp S) • w = 0) (g : (𝒥).grp) : σA 𝒥 g w = w := by
  have key : ∀ x, w.toDual (elemOf x) = augF x * w.toDual (eS hp S) := by
    intro x
    have h2 := congrArg (fun w' : DualA 𝒥 => w'.toDual (elemOf x)) h1
    simp only [DualReg.smul_apply, DualReg.zero_apply] at h2
    rw [elemOf_decompS hp S x, map_add, map_add, h0, h2, map_smul, smul_eq_mul, add_zero,
      add_zero]
  refine DualReg.ext fun c => ?_
  obtain ⟨x, rfl⟩ := elemOf_surj c
  rw [σA_apply, DualReg.smul_apply, ← elemOf_of, ← elemOf_mul, key, key, augF_mul_of S x g]

end GroupIso.W21CogenSp
