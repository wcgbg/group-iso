import GroupIso.Classical.Alg.Cogen.W20.AdjSep
import GroupIso.Classical.CharTwo.Adjoint
import GroupIso.Classical.W4AdjR.Surj
import GroupIso.Classical.W4AdjR.Simple

/-!
# One adjoint component: the chain blocks inside `A_ρ`

A helper for `W17Cogen.envCoverK_fqOut_adjoint` (`family:binary-adjoint`, `family:odd-image`, `family:binary-images`),
namespace `GroupIso.W20CogenSL`. For the adjoint component `V^δ ⊗ V^{!δ}` of a special linear factor
(instance `adjJ`, field data `SqData`, `p = 2`), split into the untwisted part `gl_n(L)` (the
conjugation action) and the twisted products:

* `chainSub`: the blocks `R = {b ∈ End_L(gl_n) : b(I) = 0, tr ∘ b = 0}` of the chain algebra
  `F_2 I + R` of `family:binary-adjoint` (`family:odd-image`, equation `family:chain-algebra`;
  for odd `n` the same formula describes `F_2 × End_L(sl_n)`);
* `exists_chainLift`: every `b ∈ R` is the action on `gl_n(L)` of some `x ∈ F_2[D]` acting as `0`
  on the twisted products. The augmentation ideal attains `R` on `gl_n(L)` (`family:binary-adjoint`:
  `W4AdjR.rankOne_root2`, the spreading `rankOneAug'_all` for even `n`, by the nonsplit chain of
  `binary_adjoint_chainProps`, and `rankOneAug'_all_odd` for odd `n`, by the simplicity of `sl_n`,
  and `W4AdjR.surj_of_rankOne2`), and the separating element `exists_xS` kills the twisted
  products. "The right ideal `e𝒜` is unchanged by prime-field restriction" (`family:binary-images`);
* `elemA`, `liftA`, `eS`, `augA`: elements of `A_ρ`, and the decomposition
  `a = ε(a) e + lift(a|_{gl} - ε(a)) + a (1 - e)` (`elemA_decomp`), with `ε` the augmentation.

All proved; the cited inputs are `Cited.guralnickTiep05_adjoint_absIrred` and
`Cited.steinberg81_derived_perfect_centralExt_split` (through `family:binary-adjoint`) and those of
`AdjSep.lean`.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.Classical.P6bOddImg

/-! ### The chain blocks -/

section Chain

variable {K : Type} [Field K] {n : ℕ}

/-- **The blocks `R` of the chain algebra** (`family:odd-image`): the `K`-linear maps of `gl_n(K)`
killing the scalars with values in `sl_n(K)`. -/
def chainSub (K : Type) [Field K] (n : ℕ) :
    Submodule K (Module.End K (Matrix (Fin n) (Fin n) K)) where
  carrier := {b | b 1 = 0 ∧ ∀ Y, (b Y).trace = 0}
  zero_mem' := ⟨rfl, fun Y => by simp⟩
  add_mem' := fun {b b'} hb hb' => ⟨by simp [hb.1, hb'.1], fun Y => by
    simp [Matrix.trace_add, hb.2 Y, hb'.2 Y]⟩
  smul_mem' := fun c {b} hb => ⟨by simp [hb.1], fun Y => by simp [Matrix.trace_smul, hb.2 Y]⟩

theorem mem_chainSub {b : Module.End K (Matrix (Fin n) (Fin n) K)} :
    b ∈ chainSub K n ↔ b 1 = 0 ∧ ∀ Y, (b Y).trace = 0 := Iff.rfl

/-- A member of `R` is a chain block (`IsChainBlock`) of the special linear form. -/
theorem isChainBlock_of_mem {b : Module.End K (Matrix (Fin n) (Fin n) K)} (hb : b ∈ chainSub K n) :
    IsChainBlock (ClForm.linear : ClForm K n) b.toAddMonoidHom := by
  refine ⟨fun c _ X _ => b.map_smul c X, fun X hX => ?_, fun X _ => ?_⟩
  · obtain ⟨-, c, rfl⟩ := (mem_scalM _).1 hX
    change b (Matrix.scalar (Fin n) c) = 0
    rw [show Matrix.scalar (Fin n) c = c • (1 : Matrix (Fin n) (Fin n) K) by
      rw [Matrix.smul_one_eq_diagonal]; rfl, b.map_smul, hb.1, smul_zero]
  · exact (mem_adjM0 _).2 ⟨AddSubgroup.mem_top _, hb.2 X⟩

end Chain

/-! ### Spreading for odd `n` -/

section Odd

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

omit [Fintype K] in
theorem trace_scalar_odd (hodd : ¬Even n) (c : K) : (Matrix.scalar (Fin n) c).trace = c := by
  have h1 : (Matrix.scalar (Fin n) c).trace = (n : K) * c := by
    simp [Matrix.trace, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Finset.sum_const,
      nsmul_eq_mul]
  have h2 : (n : K) = 1 := by
    rw [CharP.cast_eq_mod K 2, Nat.odd_iff.1 (Nat.not_even_iff_odd.1 hodd), Nat.cast_one]
  rw [h1, h2, one_mul]

/-- **Spreading a rank-one operator, odd `n`**: `sl_n` is simple (`W4AdjR.adjM0_simple2`) and meets
the scalars trivially, so the argument of `rankOneAug'_all` applies without the chain. -/
theorem rankOneAug'_all_odd (hn : 64 ≤ n) (hodd : ¬Even n)
    (hGT : Cited.IsAbsIrredSubquot (Cited.clPairRep 2 (ClForm.linear : ClForm K n) 0 false 0 true)
      Cited.traceZeroSub (Cited.traceZeroSub ⊓ Cited.scalarLine))
    {y₀ : Matrix (Fin n) (Fin n) K} (hy₀ : y₀ ∈ adjM0 (ClForm.linear : ClForm K n))
    (hy₀S : y₀ ∉ scalM (ClForm.linear : ClForm K n))
    (h₀ : RankOneAug' (ClForm.linear : ClForm K n) y₀ y₀) {w y : Matrix (Fin n) (Fin n) K}
    (hw : w ∈ adjM0 (ClForm.linear : ClForm K n)) (hy : y ∈ adjM0 (ClForm.linear : ClForm K n)) :
    RankOneAug' (ClForm.linear : ClForm K n) w y := by
  set F : ClForm K n := ClForm.linear
  have hV : F.Valid := trivial
  have hS : F.Stable := ⟨hn, trivial⟩
  have hsimp := (W4AdjR.adjM0_simple2 F hV hS (Or.inl rfl) hGT).2.2
  have hbot : adjM0 F ⊓ scalM F = ⊥ := by
    rw [eq_bot_iff]
    rintro X ⟨hX0, hXS⟩
    obtain ⟨-, c, rfl⟩ := (mem_scalM F).1 hXS
    have := ((mem_adjM0 F).1 hX0).2
    rw [trace_scalar_odd hodd] at this
    rw [this, map_zero]
    exact zero_mem _
  have hy₀0 : y₀ ≠ 0 := fun h => hy₀S (h ▸ zero_mem _)
  have hR : adjM0 F ≤ rightSet F y₀ := by
    rcases hsimp (rightSet F y₀) (by rw [hbot]; exact bot_le) (fun x hx => hx.1)
        (fun g x hx => ⟨isInv_adjM0 F hV g x hx.1, fun c hc => by
          rw [← conjRep_smul]; exact rankOneAug_conj F g (hx.2 c hc)⟩) with h | h
    · rw [hbot] at h
      exact absurd ((AddSubgroup.mem_bot).1 (h ▸ (show y₀ ∈ rightSet F y₀ from ⟨hy₀, h₀⟩)))
        hy₀0
    · exact h.ge
  have hL : adjM0 F ≤ leftSet F y := by
    rcases hsimp (leftSet F y) (by rw [hbot]; exact bot_le) (fun x hx => hx.1)
        (fun g x hx => ⟨isInv_adjM0 F hV g x hx.1, fun c hc =>
          rankOneAug_conj_left F hV g (hx.2 c hc)⟩) with h | h
    · rw [hbot] at h
      exact absurd ((AddSubgroup.mem_bot).1 (h ▸ (show y₀ ∈ leftSet F y from ⟨hy₀, (hR hy).2⟩)))
        hy₀0
    · exact h.ge
  exact (hL hw).2

/-- **The augmentation ideal attains every chain block** on `gl_n(K)`, any parity of `n`
(`family:binary-adjoint`). -/
theorem chain_mem_aug (hn : 64 ≤ n) (b : Module.End K (Matrix (Fin n) (Fin n) K))
    (hb : b ∈ chainSub K n) :
    ∃ A ∈ conjAugIdeal (ClForm.linear : ClForm K n), ∀ X, A X = b X := by
  set F : ClForm K n := ClForm.linear
  have hV : F.Valid := trivial
  have hS : F.Stable := ⟨hn, trivial⟩
  have hGT := Cited.guralnickTiep05_adjoint_absIrred (p := 2) F hV hS (Or.inl rfl) 0 false
  obtain ⟨y₀, hy₀, hy₀S, h₀⟩ := W4AdjR.rankOne_root2 F hV hS (Or.inl rfl) hGT
  have hall : ∀ w ∈ adjM0 F, ∀ y ∈ adjM0 F, RankOneAug F w y := by
    intro w hw y hy
    have h' : RankOneAug' F w y := by
      by_cases heven : Even n
      · have hperf := (Cited.steinberg81_derived_perfect_centralExt_split (p := 2) F hV
          (Or.inl hS)).1
        obtain ⟨-, -, hsimp, hns, -, -⟩ :=
          (binary_adjoint_chainProps F hV hS (Or.inl rfl) hGT hperf).1 heven
        exact rankOneAug'_all F hV (by omega) hsimp hns hy₀ hy₀S h₀ hw hy
      · exact rankOneAug'_all_odd hn heven hGT hy₀ hy₀S h₀ hw hy
    have := h' 1 (one_mem_defField F)
    rwa [one_smul] at this
  obtain ⟨A, hA, hAe⟩ := W4AdjR.surj_of_rankOne2 F hV (by omega) (Or.inl rfl) hall
    b.toAddMonoidHom (isChainBlock_of_mem hb)
  exact ⟨A, hA, fun X => hAe X (AddSubgroup.mem_top _)⟩

end Odd

/-! ### Elements of `A_ρ` for the adjoint component -/

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (adjJ I a δ t₁ t₂).p]

local notation "𝒜" => adjJ I a δ t₁ t₂

omit hcI in
/-- A preimage of an element of `SL_n(L)` for the action `ρ_δ`. -/
theorem exists_rhoM_eq (S : SqData 𝒜 a L) (e : Bool) {h : GL (Fin S.n) L}
    (hh : h ∈ slG L S.n) : ∃ g, rhoM 𝒜 S.ρ e g = (h : Matrix (Fin S.n) (Fin S.n) L) := by
  cases e
  · obtain ⟨g, hg⟩ := S.hsurj h hh
    exact ⟨g, by simp [rhoM, hg]⟩
  · have hd : dualHom S.n h ∈ slG L S.n := by
      refine MonoidHom.mem_ker.2 (Units.ext ?_)
      have h1 : ((h : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L).det = 1 :=
        congrArg Units.val (MonoidHom.mem_ker.1 hh)
      change (((h⁻¹ : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L)ᵀ).det = 1
      rw [Matrix.det_transpose, Matrix.coe_units_inv, Matrix.det_nonsing_inv, h1,
        Ring.inverse_one]
    obtain ⟨g, hg⟩ := S.hsurj _ hd
    refine ⟨g, ?_⟩
    simp only [rhoM, ↓reduceIte, hg]
    change (((dualHom S.n h)⁻¹ : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L)ᵀ = _
    rw [← map_inv]
    change ((((h⁻¹)⁻¹ : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L)ᵀ)ᵀ = _
    rw [inv_inv, Matrix.transpose_transpose]

omit hcI in
/-- **The augmentation ideal on `gl_n(L)` comes from `F_2[D]`.** -/
theorem aug_to_kD (S : SqData 𝒜 a L) (A : Module.End ℤ (Matrix (Fin S.n) (Fin S.n) L))
    (hA : A ∈ conjAugIdeal (ClForm.linear : ClForm L S.n)) :
    ∃ x : kD 𝒜, ∀ Y, actP S.ρ δ (!δ) 0 x Y = A Y := by
  induction hA using AddSubgroup.closure_induction with
  | mem A hA =>
    obtain ⟨⟨h, hh⟩, rfl⟩ := hA
    obtain ⟨g, hg⟩ := exists_rhoM_eq S δ hh
    refine ⟨MonoidAlgebra.of _ _ g - 1, fun Y => ?_⟩
    rw [actP_sub, actP_one, actP_zero_of]
    have hinv : (rhoM 𝒜 S.ρ (!δ) g)ᵀ = (((h : GL (Fin S.n) L)⁻¹ : GL (Fin S.n) L) :
        Matrix (Fin S.n) (Fin S.n) L) := by
      have e1 := rhoM_mul_not S.ρ δ g
      rw [hg] at e1
      calc (rhoM 𝒜 S.ρ (!δ) g)ᵀ
          = (((h : GL (Fin S.n) L)⁻¹ : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L) *
            ((h : Matrix (Fin S.n) (Fin S.n) L) * (rhoM 𝒜 S.ρ (!δ) g)ᵀ) := by
            rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
              Matrix.one_mul]
        _ = _ := by rw [e1, Matrix.mul_one]
    rw [hg, hinv]
    rfl
  | zero => exact ⟨0, fun Y => by unfold actP; simp⟩
  | add A A' _ _ hA hA' =>
    obtain ⟨x, hx⟩ := hA
    obtain ⟨x', hx'⟩ := hA'
    exact ⟨x + x', fun Y => by rw [actP_add, hx, hx']; rfl⟩
  | neg A _ hA =>
    obtain ⟨x, hx⟩ := hA
    exact ⟨0 - x, fun Y => by
      rw [actP_sub, hx]
      unfold actP
      simp⟩

omit hcI in
/-- **The chain blocks lie in `A_ρ`**: every `b ∈ R` is the action on `gl_n(L)` of some
`x ∈ F_2[D]` acting as `0` on the twisted products. -/
theorem exists_chainLift (hp : I.p = 2) (S : SqData 𝒜 a L)
    (b : Module.End L (Matrix (Fin S.n) (Fin S.n) L)) (hb : b ∈ chainSub L S.n) :
    ∃ x : kD 𝒜, ∀ (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L),
      actP S.ρ δ (!δ) j x Y = if (j : ℕ) = 0 then b Y else 0 := by
  obtain ⟨A, hA, hAb⟩ := @chain_mem_aug L _ _ (charP_two_of hp) S.n S.hn b hb
  obtain ⟨x, hx⟩ := aug_to_kD S A hA
  obtain ⟨xS, hxS⟩ := exists_xS hp S
  refine ⟨xS * x, fun j Y => ?_⟩
  rw [actP_mul, hxS]
  split_ifs with hj
  · have hj' : (j : ℕ) = 0 := hj
    rw [hj', hx, hAb]
  · rfl

/-! ### The image of `F_2[D]` in `A_ρ` -/

/-- The image of `x ∈ F_p[D]` in `A_ρ`. -/
noncomputable def elemA (x : kD 𝒜) : envAlg 𝒜 :=
  ⟨Matrix.toLin' (actM 𝒜 (W10Cogen.shRep 𝒜 (𝒜).shape) x), toLin'_actM_mem 𝒜 x⟩

theorem elemA_add (x y : kD 𝒜) : elemA x + elemA y = elemA (x + y) :=
  Subtype.ext (by simp only [elemA, map_add]; rfl)

theorem elemA_mul (x y : kD 𝒜) : elemA x * elemA y = elemA (x * y) :=
  Subtype.ext (by simp only [elemA, map_mul, Matrix.toLin'_mul]; rfl)

theorem elemA_smul (r : ZMod I.p) (x : kD 𝒜) : r • elemA x = elemA (r • x) :=
  Subtype.ext (by simp only [elemA, map_smul]; rfl)

theorem elemA_one : (1 : envAlg 𝒜) = elemA 1 :=
  Subtype.ext (by simp only [elemA, map_one, Matrix.toLin'_one]; rfl)

theorem elemA_sub (x y : kD 𝒜) : elemA x - elemA y = elemA (x - y) :=
  Subtype.ext (by simp only [elemA, map_sub]; rfl)

theorem elemA_of (g : (𝒜).grp) : envOf 𝒜 g = elemA (MonoidAlgebra.of _ _ g) :=
  Subtype.ext (by simp only [elemA, actM_of]; rfl)

theorem elemA_surj (c : envAlg 𝒜) : ∃ x, elemA x = c := by
  obtain ⟨x, hx⟩ := envAlg_eq_actM c
  exact ⟨x, Subtype.ext hx.symm⟩

variable (hp : I.p = 2) (S : SqData (adjJ I a δ t₁ t₂) a L)

omit hcI in
/-- **Elements are determined by their actions on the twisted products.** -/
theorem elemA_eq {x y : kD 𝒜}
    (h : ∀ (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L),
      actP S.ρ δ (!δ) j x Y = actP S.ρ δ (!δ) j y Y) :
    elemA x = elemA y :=
  Subtype.ext (toLin'_eq_of_actA S x y h)

/-- The augmentation `ε : F_p[D] → F_p`. -/
noncomputable def augA : kD 𝒜 →ₐ[ZMod I.p] ZMod I.p :=
  MonoidAlgebra.lift (ZMod I.p) (ZMod I.p) (𝒜).grp 1

theorem augA_of (g : (𝒜).grp) : augA (MonoidAlgebra.of (ZMod I.p) (𝒜).grp g) = 1 := by
  rw [augA, MonoidAlgebra.lift_of]
  rfl

omit [Fintype L] hcI in
/-- **The scalars are fixed**: `x` acts on `I ∈ gl_n(L)` by its augmentation. -/
theorem actP_zero_one {n : ℕ} (ρ : (𝒜).grp →* GL (Fin n) L) (x : kD 𝒜) :
    actP ρ δ (!δ) 0 x 1 = cL (p := I.p) (L := L) (augA x) • 1 := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [actP_zero_of, Matrix.mul_one, rhoM_mul_not, augA_of, map_one, one_smul]
  | add x y hx hy => rw [actP_add, hx, hy, map_add, map_add, add_smul]
  | smul r x hx => rw [actP_smul, hx, map_smul, smul_eq_mul, map_mul, mul_smul]

/-- The action on the untwisted part as an `L`-linear map. -/
noncomputable def actAL (x : kD 𝒜) : Module.End L (Matrix (Fin S.n) (Fin S.n) L) where
  toFun := actP S.ρ δ (!δ) 0 x
  map_add' := actP_addY S.ρ 0 x
  map_smul' c Y := actP_smulY S.ρ 0 x c Y

omit hcI in
theorem actAL_apply (x : kD 𝒜) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    actAL S x Y = actP S.ρ δ (!δ) 0 x Y := rfl

omit hcI in
/-- `x|_{gl} - ε(x)` is a chain block. -/
theorem actChain_mem (x : kD 𝒜) :
    actAL S x - cL (p := I.p) (L := L) (augA x) • 1 ∈ chainSub L S.n := by
  refine ⟨?_, fun Y => ?_⟩
  · simp [actAL_apply, actP_zero_one]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, actAL_apply,
      Matrix.trace_sub, Matrix.trace_smul]
    induction x using MonoidAlgebra.induction_on generalizing Y with
    | of g =>
      rw [actP_zero_of, augA_of, map_one, one_smul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        rhoM_not_mul, Matrix.one_mul, sub_self]
    | add x y hx hy =>
      rw [actP_add, Matrix.trace_add, map_add, map_add, add_smul, add_sub_add_comm, hx, hy,
        add_zero]
    | smul r x hx =>
      have h := hx Y
      rw [actP_smul, Matrix.trace_smul, map_smul augA r x]
      simp only [smul_eq_mul, map_mul] at h ⊢
      linear_combination (cL (p := I.p) (L := L) r) * h

omit hcI in
/-- `b ∘ x|_{gl}` is a chain block. -/
theorem mul_actAL_mem {b : Module.End L (Matrix (Fin S.n) (Fin S.n) L)} (hb : b ∈ chainSub L S.n)
    (x : kD 𝒜) : b * actAL S x ∈ chainSub L S.n := by
  refine ⟨?_, fun Y => hb.2 _⟩
  rw [mul_apply_eq_comp, actAL_apply, actP_zero_one, b.map_smul, hb.1, smul_zero]

/-- A lift of `b ∈ R` to `F_2[D]`. -/
noncomputable def liftXA (b : chainSub L S.n) : kD 𝒜 :=
  Classical.choose (exists_chainLift hp S b.1 b.2)

omit hcI in
theorem liftXA_spec (b : chainSub L S.n) (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    actP S.ρ δ (!δ) j (liftXA hp S b) Y =
      if (j : ℕ) = 0 then (b : Module.End L _) Y else 0 :=
  Classical.choose_spec (exists_chainLift hp S b.1 b.2) j Y

/-- **`R` inside `A_ρ`**: `liftA b` acts as `b` on `gl_n(L)` and as `0` on the twisted
products. -/
noncomputable def liftA (b : chainSub L S.n) : envAlg 𝒜 := elemA (liftXA hp S b)

/-- An element acting as the identity on `gl_n(L)` and as `0` on the twisted products. -/
noncomputable def xS : kD 𝒜 := Classical.choose (exists_xS hp S)

omit hcI in
theorem xS_spec (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    actP S.ρ δ (!δ) j (xS hp S) Y = if (j : ℕ) = 0 then Y else 0 :=
  Classical.choose_spec (exists_xS hp S) j Y

/-- The central idempotent of `A_ρ` of the untwisted part. -/
noncomputable def eS : envAlg 𝒜 := elemA (xS hp S)

omit hcI in
theorem liftA_add (b b' : chainSub L S.n) : liftA hp S (b + b') = liftA hp S b + liftA hp S b' := by
  rw [liftA, liftA, liftA, elemA_add]
  refine elemA_eq S fun j Y => ?_
  rw [actP_add, liftXA_spec, liftXA_spec, liftXA_spec]
  split_ifs <;> simp

omit hcI in
theorem liftA_smulF (r : ZMod I.p) (b : chainSub L S.n) :
    liftA hp S (cL (p := I.p) (L := L) r • b) = r • liftA hp S b := by
  rw [liftA, liftA, elemA_smul]
  refine elemA_eq S fun j Y => ?_
  rw [actP_smul, liftXA_spec, liftXA_spec]
  split_ifs <;> simp

/-- `b` followed by the action of `x` on `gl_n(L)`. -/
noncomputable def mulTA (b : chainSub L S.n) (x : kD 𝒜) : chainSub L S.n :=
  ⟨b.1 * actAL S x, mul_actAL_mem S b.2 x⟩

omit hcI in
theorem liftA_mul_elemA (b : chainSub L S.n) (x : kD 𝒜) :
    liftA hp S b * elemA x = liftA hp S (mulTA S b x) := by
  rw [liftA, liftA, elemA_mul]
  refine elemA_eq S fun j Y => ?_
  rw [actP_mul, liftXA_spec, liftXA_spec]
  split_ifs with h
  · simp only [mulTA, mul_apply_eq_comp, actAL_apply]
    have h' : (j : ℕ) = 0 := h
    rw [h']
  · rfl

/-- The chain block `x|_{gl} - ε(x)`. -/
noncomputable def actChain (x : kD 𝒜) : chainSub L S.n :=
  ⟨actAL S x - cL (p := I.p) (L := L) (augA x) • 1, actChain_mem S x⟩

omit hcI in
/-- **The decomposition** `a = ε(a) e + lift(a|_{gl} - ε(a)) + a (1 - e)`. -/
theorem elemA_decomp (x : kD 𝒜) :
    elemA x = augA x • eS hp S + liftA hp S (actChain S x) + elemA x * (1 - eS hp S) := by
  rw [eS, elemA_one, elemA_sub, elemA_mul, elemA_smul, liftA, elemA_add, elemA_add]
  refine elemA_eq S fun j Y => ?_
  rw [actP_add, actP_add, actP_smul, actP_mul, liftXA_spec, actP_sub, xS_spec, actP_one]
  split_ifs with h
  · simp only [actChain, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      actAL_apply, sub_self, actP_zeroY, add_zero]
    have h' : (j : ℕ) = 0 := h
    rw [h']
    abel
  · simp

end GroupIso.W20CogenSL
