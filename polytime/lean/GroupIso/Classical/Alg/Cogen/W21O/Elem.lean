import GroupIso.Classical.Alg.Cogen.W21O.KLevel
import GroupIso.Classical.Alg.Cogen.W21O.Sep
import GroupIso.Classical.Alg.Cogen.W20.SqDualT

/-!
# One orthogonal square component: the untwisted part of `A_ρ` and its dual

A helper for `W19CogenTy.envCoverK_fqOut_omega` (`family:orthogonal-image`, `family:binary-images`), namespace
`GroupIso.W21CogenO`. For the component `V ⊗ V` of an orthogonal factor `a` in characteristic two
(instance `sqJ I a false t₁ t₂`), the field data `OmData` give the defining field `L`
(`|L| = 2^f`), a nondegenerate stable quadratic form `Q` on `L^n`, the natural representation
`ρ : D → Ω(Q)` (onto) and coordinates `U_e` of the natural module (`e = false`) and of its dual
(`e = true`). Over `L` the component splits into the twisted products
`T_j = L^n ⊗ (L^n)^{[j]}` (`W20CogenSL.psiE`), with the untwisted square `T = T_0`.

* `exists_eT`, `eT`: an element of `A_ρ` acting as `1` on `T` and as `0` on `T_j`, `j ≠ 0`
  (`sep_omega` and the trace descent `W20CogenSL.descent_Y`);
* `exists_liftB0`, `lift`: every `b ∈ 𝓑₀ = 𝓑 ∩ ker α` is the action on `T` of an element of
  `A_ρ` acting as `0` on the `T_j`, `j ≠ 0`: the prime-field enveloping algebra of `Ω(Q)` on `T` is
  `F_2 I + 𝓑₀` (`family:orthogonal-image`, `orthogonal_envFp`), "the right ideal `e𝒜` is unchanged
  by prime-field restriction" (`family:binary-images`);
* `elemOf_decomp`: `x = aug(x) e + lift(x|_T - aug(x)) + x (1 - e)` (`aug` the augmentation);
* `fK`: the defining-field functional of `f ∈ D(A_ρ)` on `𝓑₀` ("its `F_2`-dual is identified with
  the same defining-field injective by the field-trace pairing", `family:binary-images`), with
  `fK_equivariant`;
* `eq_zero_of_fK`, `fixed_of_fK`: an element `f` with `fK f = 0` on `𝓑₀` and `(1 - e) f = 0` is
  fixed by `D` and determined by `f(e)`.

All proved; the cited inputs are those of `family_orthogonal_image` and `sep_omega`.
-/

namespace GroupIso.W21CogenO

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL

/-- **The field data of an orthogonal factor**: the field `L`, `|L| = p^f`, a nondegenerate stable
quadratic form `Q` on `L^n`, the natural representation `ρ` of `D` onto `Ω(Q)`, and coordinates
`U_e` of the natural module (`e = false`) and of its dual (`e = true`). -/
structure OmData (I : ReprRedInst) [Fact I.p.Prime] (a : ℕ) (L : Type) [Field L] [Fintype L]
    [CharP L I.p] where
  f : ℕ
  n : ℕ
  hf : Fintype.card L = I.p ^ f
  hf1 : 1 ≤ f
  Q : QuadraticForm L (Fin n → L)
  hV : (ClForm.orthogonal Q).Valid
  hS : (ClForm.orthogonal Q).Stable
  ρ : I.grp →* GL (Fin n) L
  hmem : ∀ g, ρ g ∈ omegaG Q
  hsurj : ∀ h ∈ omegaG Q, ∃ g, ρ g = h
  U : Bool → Matrix (Fin n) (Fin (I.d a)) L
  hU : ∀ e, CoordBij (p := I.p) (U e)
  hint : ∀ e g, U e * (natMat I a e g).map cL = rhoM I ρ e g * U e

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (sqJ I a false t₁ t₂).p]

local notation "𝒥" => sqJ I a false t₁ t₂

namespace OmData

variable (S : OmData (sqJ I a false t₁ t₂) a L)

/-- `ρ` as a homomorphism onto `Ω(Q)`. -/
noncomputable def σ : (𝒥).grp →* omegaG S.Q := S.ρ.codRestrict _ S.hmem

omit hcI in
theorem σ_val (g : (𝒥).grp) : ((S.σ g : omegaG S.Q) : GL (Fin S.n) L) = S.ρ g := rfl

omit hcI in
theorem σ_surj : Function.Surjective S.σ := by
  rintro ⟨h, hh⟩
  obtain ⟨g, hg⟩ := S.hsurj h hh
  exact ⟨g, Subtype.ext hg⟩

omit hcI in
theorem hn : 64 ≤ S.n := S.hS.1

end OmData

variable (hp : I.p = 2) (S : OmData (sqJ I a false t₁ t₂) a L)

local notation "Mt" => Matrix (Fin S.n) (Fin S.n) L
local notation "ρT" => sqRep (omegaG S.Q)
local notation "ω" => omegaMat (polarMat S.Q)

omit hcI in
/-- The action of `g` on the untwisted square is the tensor-square action of `Ω(Q)`. -/
theorem actT_zero_of (g : (𝒥).grp) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    actT S.ρ false 0 (MonoidAlgebra.of _ _ g) Y = ρT (S.σ g) Y := by
  rw [actT_of]
  simp only [rhoM, Bool.false_eq_true, ↓reduceIte, pow_zero, pow_one]
  exact congrArg (fun M => _ * Y * Mᵀ) (Matrix.map_id' _)

/-! ### The idempotent `e` of the untwisted square -/

include hp in
omit hcI in
/-- **The idempotent of the untwisted square**: some `x ∈ F_2[D]` acts as `1` on `T_0` and as `0`
on `T_j`, `0 < j < f`. -/
theorem exists_eT :
    ∃ x : kD 𝒥, ∀ (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L),
      actT S.ρ false j x Y = (if (j : ℕ) = 0 then (1 : L) else 0) • Y := by
  classical
  have he : Fintype.card L = 2 ^ S.f := by rw [S.hf, hp]
  obtain ⟨c, hc⟩ := sep_omega (hK2 := charP_two_of hp) S.hV S.hS he (G := (𝒥).grp) S.ρ
    S.hmem S.hsurj
  have hfr : ∀ i (M : Matrix (Fin S.n) (Fin S.n) L),
      M.map (fr (p := I.p) i) = M.map fun z => z ^ 2 ^ i := by
    intro i M
    ext x y
    simp only [map_apply, fr_apply, hp]
  let _ : Algebra (ZMod I.p) L := ZMod.algebra L I.p
  obtain ⟨μ, hμ⟩ := exists_trace_one (p := I.p) S.hf S.hf1
  let κ : ℕ → ℕ → L := fun i k => if i % S.f = k % S.f then 1 else 0
  have hc' : ∀ (i k : ℕ) (Y : Matrix (Fin S.n) (Fin S.n) L),
      ∑ g ∈ c.coeff.support, c.coeff g •
        ((rhoM 𝒥 S.ρ false g).map (fr (p := I.p) i) * Y *
          ((rhoM 𝒥 S.ρ false g).map (fr (p := I.p) k))ᵀ) = κ i k • Y := by
    intro i k Y
    simp only [hfr]
    have := hc i k Y
    simp only [rhoM] at this ⊢
    exact this
  refine ⟨∑ g ∈ c.coeff.support, Algebra.trace (ZMod I.p) L (μ * c.coeff g) •
    MonoidAlgebra.of (ZMod I.p) (𝒥).grp g, fun j Y => ?_⟩
  rw [actT_sum]
  have hd := descent_Y (p := I.p) S.hf (rhoM 𝒥 S.ρ false) c.coeff.support c.coeff κ hc' μ Y j
  refine Eq.trans hd ?_
  congr 1
  have hκ : ∀ l ∈ Finset.range S.f, κ (S.f - l) (j + (S.f - l)) = if (j : ℕ) = 0 then 1 else 0 := by
    intro l hl
    have hlf : l < S.f := Finset.mem_range.1 hl
    simp only [κ]
    by_cases hj : (j : ℕ) = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false]
      intro h
      have h' : (S.f - l + j) ≡ (S.f - l + 0) [MOD S.f] := by
        rw [add_zero, add_comm]; exact h.symm
      have := Nat.ModEq.add_left_cancel' (S.f - l) h'
      rw [Nat.ModEq, Nat.mod_eq_of_lt j.2, Nat.zero_mod] at this
      exact hj this
  rw [Finset.sum_congr rfl fun l hl => by rw [hκ l hl]]
  by_cases hj : (j : ℕ) = 0
  · simp only [hj, ↓reduceIte, mul_one]
    rw [← cL_trace S.hf, hμ, map_one]
  · simp [hj]

/-- An element acting as `1` on `T` and as `0` on the twisted products. -/
noncomputable def eTx : kD 𝒥 := Classical.choose (exists_eT hp S)

omit hcI in
theorem eTx_spec (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    actT S.ρ false j (eTx hp S) Y = (if (j : ℕ) = 0 then (1 : L) else 0) • Y :=
  Classical.choose_spec (exists_eT hp S) j Y

omit hcI in
/-- **Elements are determined by their actions on the twisted products.** -/
theorem elemOf_eq' {x y : kD 𝒥}
    (h : ∀ (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L),
      actT S.ρ false j x Y = actT S.ρ false j y Y) :
    elemOf x = elemOf y :=
  Subtype.ext (toLin'_eq_of_actT S.hf S.ρ (S.hU false) (S.hint false) x y h)

/-- The idempotent of `A_ρ` acting as `1` on `T` and as `0` on the twisted products. -/
noncomputable def eT : envAlg 𝒥 := elemOf (eTx hp S)

omit hcI in
theorem eT_comm (g : (𝒥).grp) : eT hp S * envOf 𝒥 g = envOf 𝒥 g * eT hp S := by
  rw [eT, ← elemOf_of, ← elemOf_mul, ← elemOf_mul]
  refine elemOf_eq' S fun j Y => ?_
  rw [actT_mul, actT_mul, eTx_spec, eTx_spec, actT_smulY]

/-! ### `𝓑₀` inside `A_ρ` -/

include hp in
omit hcI in
/-- **`𝓑₀` lies in `A_ρ`**: every `b ∈ 𝓑₀` is the action on `T_0` of some `x ∈ F_2[D]` acting
as `0` on the twisted products `T_j`, `0 < j < f`. -/
theorem exists_liftB0 {b : Module.End L (Matrix (Fin S.n) (Fin S.n) L)} (hb : b ∈ B0 S.Q) :
    ∃ x : kD 𝒥, ∀ (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L),
      actT S.ρ false j x Y = if (j : ℕ) = 0 then b Y else 0 := by
  classical
  have hFp := (@family_orthogonal_image L _ _ (charP_two_of hp) S.n S.Q S.hV S.hS).2.2
  have hb' : b ∈ envFp ρT := by
    rw [hFp]
    exact AddSubgroup.mem_sup_right hb
  clear hb
  induction hb' using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨h, rfl⟩ := hy
    obtain ⟨g, hg⟩ := S.σ_surj h
    refine ⟨eTx hp S * MonoidAlgebra.of _ _ g, fun j Y => ?_⟩
    rw [actT_mul, eTx_spec]
    split_ifs with hj
    · rw [one_smul, hj, actT_zero_of, hg]
    · rw [zero_smul]
  | zero => exact ⟨0, fun j Y => by unfold actT; simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨x, hx⟩ := hy
    obtain ⟨x', hx'⟩ := hz
    refine ⟨x + x', fun j Y => ?_⟩
    rw [actT_add, hx, hx']
    split_ifs <;> simp
  | neg y _ hy =>
    obtain ⟨x, hx⟩ := hy
    refine ⟨-x, fun j Y => ?_⟩
    rw [show -x = (-1 : ZMod I.p) • x by simp, actT_smul, hx]
    split_ifs <;> simp

/-- A lift of `b ∈ 𝓑₀` to `F_2[D]`. -/
noncomputable def liftX (b : B0 S.Q) : kD 𝒥 := Classical.choose (exists_liftB0 hp S b.2)

omit hcI in
theorem liftX_spec (b : B0 S.Q) (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    actT S.ρ false j (liftX hp S b) Y = if (j : ℕ) = 0 then (b : Module.End L _) Y else 0 :=
  Classical.choose_spec (exists_liftB0 hp S b.2) j Y

/-- **`𝓑₀` inside `A_ρ`**: `lift b` acts as `b` on `T` and as `0` on the twisted products. -/
noncomputable def lift (b : B0 S.Q) : envAlg 𝒥 := elemOf (liftX hp S b)

omit hcI in
theorem lift_add (b b' : B0 S.Q) : lift hp S (b + b') = lift hp S b + lift hp S b' := by
  rw [lift, lift, lift, ← elemOf_add]
  refine elemOf_eq' S fun j Y => ?_
  rw [actT_add, liftX_spec, liftX_spec, liftX_spec]
  split_ifs <;> simp

omit hcI in
theorem lift_smulF (r : ZMod I.p) (b : B0 S.Q) :
    lift hp S (cL (p := I.p) (L := L) r • b) = r • lift hp S b := by
  rw [lift, lift, ← elemOf_smul]
  refine elemOf_eq' S fun j Y => ?_
  rw [actT_smul, liftX_spec, liftX_spec]
  split_ifs <;> simp

omit hcI in
/-- `b ∘ g` stays in the enveloping algebra. -/
theorem comp_mem_envAlg {b : Module.End L (Matrix (Fin S.n) (Fin S.n) L)} (hbE : b ∈ envAlg ρT)
    (g : omegaG S.Q) : b ∘ₗ ρT g ∈ envAlg ρT := by
  induction hbE using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    rw [← Module.End.mul_eq_comp, ← map_mul]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [LinearMap.add_comp]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ c hx

omit hcI in
/-- `b ∘ g` stays in `𝓑₀`. -/
theorem comp_mem_B0 {b : Module.End L (Matrix (Fin S.n) (Fin S.n) L)} (hb : b ∈ B0 S.Q)
    (g : omegaG S.Q) : b ∘ₗ ρT g ∈ B0 S.Q := by
  obtain ⟨hbE, hbω⟩ := (mem_B0 S.Q).1 hb
  refine (mem_B0 S.Q).2 ⟨comp_mem_envAlg S hbE g, ?_⟩
  rw [LinearMap.comp_apply, sqRep_omega S.hV, hbω]

/-- `b` followed by the action of `g` on `T`. -/
noncomputable def mulT (b : B0 S.Q) (g : (𝒥).grp) : B0 S.Q :=
  ⟨(b : Module.End L _) ∘ₗ ρT (S.σ g), comp_mem_B0 S b.2 _⟩

omit hcI in
theorem lift_mul_envOf (b : B0 S.Q) (g : (𝒥).grp) :
    lift hp S b * envOf 𝒥 g = lift hp S (mulT S b g) := by
  rw [lift, lift, ← elemOf_of, ← elemOf_mul]
  refine elemOf_eq' S fun j Y => ?_
  rw [actT_mul, liftX_spec, liftX_spec]
  split_ifs with h
  · simp only [mulT, LinearMap.comp_apply]
    rw [h, actT_zero_of]
  · rfl

/-! ### The augmentation and the decomposition of `A_ρ` -/

/-- The augmentation `F_2[D] → F_2`. -/
noncomputable def aug : kD 𝒥 →ₐ[ZMod I.p] ZMod I.p :=
  MonoidAlgebra.lift (ZMod I.p) (ZMod I.p) (𝒥).grp 1

theorem aug_of (g : (𝒥).grp) : aug (I := I) (a := a) (t₁ := t₁) (t₂ := t₂)
    (MonoidAlgebra.of _ _ g) = 1 := by
  simp [aug]

omit hcI in
/-- The action of `x` on the untwisted square, as an `L`-linear map. -/
theorem actTL_mem_envAlg (x : kD 𝒥) : actTL S.ρ false 0 x ∈ envAlg ρT := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    have : actTL S.ρ false 0 (MonoidAlgebra.of _ _ g) = ρT (S.σ g) :=
      LinearMap.ext fun Y => by rw [actTL_apply, actT_zero_of]
    rw [this]
    exact Submodule.subset_span ⟨_, rfl⟩
  | add x y hx hy =>
    have : actTL S.ρ false 0 (x + y) = actTL S.ρ false 0 x + actTL S.ρ false 0 y :=
      LinearMap.ext fun Y => by rw [actTL_apply, actT_add]; rfl
    rw [this]
    exact Submodule.add_mem _ hx hy
  | smul r x hx =>
    have : actTL S.ρ false 0 (r • x) = cL (p := I.p) (L := L) r • actTL S.ρ false 0 x :=
      LinearMap.ext fun Y => by rw [actTL_apply, actT_smul]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

omit hcI in
theorem actT_omega (x : kD 𝒥) :
    actT S.ρ false 0 x ω = cL (p := I.p) (L := L) (aug x) • ω := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [actT_zero_of, sqRep_omega S.hV, aug_of, map_one, one_smul]
  | add x y hx hy => rw [actT_add, hx, hy, map_add, map_add, add_smul]
  | smul r x hx => rw [actT_smul, hx, map_smul, smul_eq_mul, map_mul, smul_smul]

omit hcI in
/-- `x|_T - aug(x)` lies in `𝓑₀`. -/
theorem b0_mem (x : kD 𝒥) :
    actTL S.ρ false 0 x - cL (p := I.p) (L := L) (aug x) • (1 : Module.End L Mt) ∈ B0 S.Q := by
  refine (mem_B0 S.Q).2 ⟨Submodule.sub_mem _ (actTL_mem_envAlg S x) (Submodule.smul_mem _ _ ?_), ?_⟩
  · rw [show (1 : Module.End L Mt) = ρT 1 from (map_one _).symm]
    exact Submodule.subset_span ⟨_, rfl⟩
  · rw [LinearMap.sub_apply, actTL_apply, actT_omega, LinearMap.smul_apply, one_apply_eq_self,
      sub_self]

/-- `x|_T - aug(x)`, an element of `𝓑₀`. -/
noncomputable def b0 (x : kD 𝒥) : B0 S.Q := ⟨_, b0_mem S x⟩

omit hcI in
theorem actT_one' (j : ℕ) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    actT S.ρ false j (1 : kD 𝒥) Y = Y := actT_one S.ρ j Y

omit hcI in
/-- **The decomposition `x = aug(x) e + lift(x|_T - aug(x)) + x (1 - e)`.** -/
theorem elemOf_decomp (x : kD 𝒥) :
    elemOf x = aug x • eT hp S + lift hp S (b0 S x) + elemOf x * (1 - eT hp S) := by
  rw [eT, ← elemOf_one, ← elemOf_sub, ← elemOf_mul, lift, ← elemOf_smul, ← elemOf_add,
    ← elemOf_add]
  refine elemOf_eq' S fun j Y => ?_
  rw [actT_add, actT_add, actT_smul, actT_mul, liftX_spec, actT_sub, eTx_spec, actT_one']
  split_ifs with h
  · simp only [b0, one_smul, sub_self, actT_zeroY, add_zero, LinearMap.sub_apply, actTL_apply,
      LinearMap.smul_apply, one_apply_eq_self]
    rw [h]
    abel
  · simp only [zero_smul, smul_zero, sub_zero, zero_add]

/-! ### The defining-field functional `fK` -/

/-- A linear projection onto `𝓑₀`. -/
noncomputable def projB0 : Module.End L Mt →ₗ[L] B0 S.Q :=
  Submodule.projectionOnto (B0 S.Q) _ (Classical.choose_spec (B0 S.Q).exists_isCompl)

omit hcI in
theorem projB0_self (b : B0 S.Q) : projB0 S b = b :=
  Submodule.projectionOnto_apply_left _ b

variable [Algebra (ZMod I.p) L]

omit hcI in
theorem algebraMap_smul_B0 (r : ZMod I.p) (c : L) (b : B0 S.Q) :
    (r • c) • b = cL (p := I.p) (L := L) r • (c • b) := by
  rw [Algebra.smul_def, ← cL_eq_algebraMap, mul_smul]

/-- `λ ↦ f(lift(λ b'))`, `b'` the projection of `b` on `𝓑₀`. -/
noncomputable def phiF (f : DualA 𝒥) (c : Module.End L Mt) : Module.Dual (ZMod I.p) L where
  toFun t := f.toDual (lift hp S (t • projB0 S c))
  map_add' t t' := by rw [add_smul, lift_add, map_add]
  map_smul' r t := by
    rw [algebraMap_smul_B0, lift_smulF, map_smul]
    rfl

/-- **The defining-field functional of `f ∈ D(A_ρ)`** on `End_L(T)`, through the projection on
`𝓑₀`: `Tr(λ · fK f (b)) = f(lift(λ b))` for `b ∈ 𝓑₀`. -/
noncomputable def fK (f : DualA 𝒥) : Module.Dual L (Module.End L Mt) where
  toFun c := sharp (phiF hp S f c)
  map_add' c c' := by
    rw [← sharp_add]
    congr 1
    refine LinearMap.ext fun t => ?_
    simp only [phiF, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, smul_add,
      lift_add]
  map_smul' c b := by
    refine sharp_eq fun y => ?_
    rw [RingHom.id_apply, smul_eq_mul,
      show c * sharp (phiF hp S f b) * y = sharp (phiF hp S f b) * (y * c) by ring,
      trace_sharp_mul]
    simp only [phiF, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_smul]

omit hcI in
theorem fK_apply (f : DualA 𝒥) (c : Module.End L Mt) : fK hp S f c = sharp (phiF hp S f c) :=
  rfl

omit hcI in
/-- `Tr(fK f (b)) = f(lift b)` on `𝓑₀`. -/
theorem trace_fK (f : DualA 𝒥) (b : B0 S.Q) :
    Algebra.trace (ZMod I.p) L (fK hp S f b) = f.toDual (lift hp S b) := by
  have := trace_sharp_mul (phiF hp S f b) 1
  rw [mul_one] at this
  rw [fK_apply, this]
  simp [phiF, projB0_self]

omit hcI in
theorem fK_add (f f' : DualA 𝒥) : fK hp S (f + f') = fK hp S f + fK hp S f' := by
  refine LinearMap.ext fun b => ?_
  rw [LinearMap.add_apply, fK_apply, fK_apply, fK_apply, ← sharp_add]
  congr 1

omit hcI in
theorem fK_zero : fK hp S (0 : DualA 𝒥) = 0 := by
  refine LinearMap.ext fun b => ?_
  rw [LinearMap.zero_apply, fK_apply]
  have : phiF hp S 0 b = 0 := LinearMap.ext fun c => DualReg.zero_apply _
  rw [this, sharp_zero]

omit hcI in
/-- **`fK` is equivariant**: `fK (g f) (b) = fK f (b ∘ g|_T)` on `𝓑₀`. -/
theorem fK_equivariant (g : (𝒥).grp) (f : DualA 𝒥) (b : B0 S.Q) :
    fK hp S (σA 𝒥 g f) b = fK hp S f (mulT S b g) := by
  rw [fK_apply, fK_apply]
  congr 1
  refine LinearMap.ext fun c => ?_
  simp only [phiF, LinearMap.coe_mk, AddHom.coe_mk, σA_apply, DualReg.smul_apply, projB0_self]
  rw [lift_mul_envOf]
  congr 2

omit hcI in
/-- If `fK f = 0` on `𝓑₀` then `f` vanishes on `lift(𝓑₀) ⊆ A_ρ`. -/
theorem fK_eq_zero {f : DualA 𝒥} (h : ∀ b : B0 S.Q, fK hp S f b = 0) (b : B0 S.Q) :
    f.toDual (lift hp S b) = 0 := by
  rw [← trace_fK, h, map_zero]

/-! ### The part of `D(A_ρ)` killed by `fK` and `1 - e` -/

omit hcI in
theorem eval_of_fK {f : DualA 𝒥} (h : ∀ b : B0 S.Q, fK hp S f b = 0)
    (h1 : (1 - eT hp S) • f = 0) (x : kD 𝒥) :
    f.toDual (elemOf x) = aug x * f.toDual (eT hp S) := by
  have e1 := congrArg (fun w : DualA 𝒥 => w.toDual (elemOf x)) h1
  simp only [DualReg.smul_apply, DualReg.zero_apply] at e1
  rw [elemOf_decomp hp S x, map_add, map_add, fK_eq_zero hp S h, e1, map_smul, smul_eq_mul]
  ring

omit hcI in
/-- **An element killed by `fK` and `1 - e` is determined by its value at `e`.** -/
theorem eq_zero_of_fK {f : DualA 𝒥} (h : ∀ b : B0 S.Q, fK hp S f b = 0)
    (h1 : (1 - eT hp S) • f = 0) (he : f.toDual (eT hp S) = 0) : f = 0 := by
  refine DualReg.ext fun c => ?_
  obtain ⟨x, rfl⟩ := elemOf_surj c
  rw [eval_of_fK hp S h h1, he, mul_zero, DualReg.zero_apply]

omit hcI in
/-- **An element killed by `fK` and `1 - e` is fixed by `D`.** -/
theorem fixed_of_fK {f : DualA 𝒥} (h : ∀ b : B0 S.Q, fK hp S f b = 0)
    (h1 : (1 - eT hp S) • f = 0) (g : (𝒥).grp) : σA 𝒥 g f = f := by
  refine DualReg.ext fun c => ?_
  obtain ⟨x, rfl⟩ := elemOf_surj c
  rw [σA_apply, DualReg.smul_apply, ← elemOf_of, ← elemOf_mul, eval_of_fK hp S h h1,
    eval_of_fK hp S h h1, map_mul, aug_of, mul_one]

end GroupIso.W21CogenO
