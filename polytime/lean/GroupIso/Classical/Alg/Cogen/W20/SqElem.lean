import GroupIso.Classical.Alg.Cogen.W20.SqCoord
import GroupIso.Classical.Alg.Cogen.W20.SqSep
import GroupIso.Classical.Alg.Cogen.W15.SLSquare
import GroupIso.Classical.Alg.Cogen.W15.SqDual

/-!
# One square component: the defining-field scalars and `End_{K[x]}(T)` inside `A_ρ`

A helper for `W17Cogen.envCoverK_fqOut_square` (`family:binary-images`), namespace
`GroupIso.W20CogenSL`. For the square component `V^δ ⊗ V^δ` of a special linear factor (instance
`sqJ`, field data `SqData`, `p = 2`), split into the twisted products `T_j = L^n ⊗ (L^n)^{[j]}`:

* `exists_xLam`: for every `λ ∈ L` some `x ∈ F_2[D]` acts as `λ` on the untwisted square
  `T = T_0` and as `0` on every `T_j`, `j ≠ 0` (`sep_untwisted` and `descent_Y`);
* `exists_lift`: every `b ∈ End_{K[x]}(T)` (the commutant of the transpose) is the action on `T`
  of some `x ∈ F_2[D]` acting as `0` on the `T_j`, `j ≠ 0`: the enveloping algebra of `SL_n(L)` on
  `T` is `End_{K[x]}(T)` (`W15Cogen.sl_square_envAlg`), and the elements of the first item turn
  `F_2`-combinations into `L`-combinations;
* `actT_zero_mem`: conversely every `x` acts on `T` by an element of `End_{K[x]}(T)`.

"For a primitive idempotent `e` associated with a nontrivial simple module, the right ideal `e𝒜`
is unchanged by prime-field restriction" (`family:binary-images`): here, `A_ρ` contains
`End_{K[x]}(T)` as the direct factor acting on `T`.

All proved; the cited inputs are those of `SLPieces.lean` (through `sep_untwisted`).
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen

/-- Characteristic two from `p = 2` (used inline, to keep a single `CharP` instance in context). -/
theorem charP_two_of {L : Type} [Field L] {p : ℕ} [h : CharP L p] (hp : p = 2) : CharP L 2 :=
  hp ▸ h

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (sqJ I a δ t₁ t₂).p]

local notation "𝒥" => sqJ I a δ t₁ t₂


omit [Fintype L] hcI in
theorem actT_sum {n : ℕ} (ρ : (𝒥).grp →* GL (Fin n) L) (j : ℕ) (s : Finset (𝒥).grp)
    (t : (𝒥).grp → ZMod I.p) (Y : Matrix (Fin n) (Fin n) L) :
    actT ρ δ j (∑ g ∈ s, t g • MonoidAlgebra.of (ZMod I.p) (𝒥).grp g) Y =
      ∑ g ∈ s, cL (p := I.p) (L := L) (t g) •
        (rhoM 𝒥 ρ δ g * Y * ((rhoM 𝒥 ρ δ g).map fun z => z ^ I.p ^ j)ᵀ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold actT
    simp
  | insert g s hg ih =>
    rw [Finset.sum_insert hg, Finset.sum_insert hg, actT_add, actT_smul, actT_of, ih]

omit hcI in
/-- **The defining-field scalars on the untwisted square**: for `λ ∈ L` some `x ∈ F_2[D]` acts as
`λ` on `T_0` and as `0` on `T_j`, `0 < j < f`. -/
theorem exists_xLam (hp : I.p = 2) (S : SqData 𝒥 a L) (lam : L) :
    ∃ x : kD 𝒥, ∀ (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L),
      actT S.ρ δ j x Y = (if (j : ℕ) = 0 then lam else 0) • Y := by
  classical
  -- the separating element over `L`
  have he : Fintype.card L = 2 ^ S.f := by rw [S.hf, hp]
  obtain ⟨c, hc⟩ := @sep_untwisted L _ _ (charP_two_of hp) S.n S.hn S.f he (𝒥).grp _ _ S.ρ S.hmem
    S.hsurj δ
  have hfr : ∀ i (M : Matrix (Fin S.n) (Fin S.n) L),
      M.map (fr (p := I.p) i) = M.map fun z => z ^ 2 ^ i := by
    intro i M
    ext x y
    simp only [map_apply, fr_apply, hp]
  -- the trace descent
  let _ : Algebra (ZMod I.p) L := ZMod.algebra L I.p
  obtain ⟨μ, hμ⟩ := exists_trace_one (p := I.p) S.hf S.hf1
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hμ
    exact zero_ne_one hμ
  let κ : ℕ → ℕ → L := fun i k => if i % S.f = 0 ∧ k % S.f = 0 then lam * μ⁻¹ else 0
  have hc' : ∀ (i k : ℕ) (Y : Matrix (Fin S.n) (Fin S.n) L),
      ∑ g ∈ c.coeff.support, (lam * μ⁻¹ * c.coeff g) •
        ((rhoM 𝒥 S.ρ δ g).map (fr (p := I.p) i) * Y *
          ((rhoM 𝒥 S.ρ δ g).map (fr (p := I.p) k))ᵀ) = κ i k • Y := by
    intro i k Y
    simp only [hfr, mul_smul, ← Finset.smul_sum]
    have := hc i k Y
    simp only [rhoM] at this ⊢
    rw [this, smul_smul]
    simp only [κ]
    split_ifs <;> simp
  refine ⟨∑ g ∈ c.coeff.support, Algebra.trace (ZMod I.p) L (μ * (lam * μ⁻¹ * c.coeff g)) •
    MonoidAlgebra.of (ZMod I.p) (𝒥).grp g, fun j Y => ?_⟩
  rw [actT_sum]
  have hd := descent_Y (p := I.p) S.hf (rhoM 𝒥 S.ρ δ) c.coeff.support
    (fun g => lam * μ⁻¹ * c.coeff g) κ hc' μ Y j
  refine Eq.trans hd ?_
  congr 1
  simp only [fr_apply]
  -- only `l = 0` contributes, and only for `j = 0`
  rw [Finset.sum_eq_single 0]
  · simp only [κ, Nat.sub_zero, Nat.mod_self, true_and, pow_zero, pow_one]
    have hj : ((j : ℕ) + S.f) % S.f = j := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    rw [hj]
    split_ifs with h
    · field_simp
    · simp
  · intro l hl hl0
    have hlf : l < S.f := Finset.mem_range.1 hl
    have : (S.f - l) % S.f ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp [κ, this, (Fact.out : I.p.Prime).ne_zero]
  · intro h
    exact absurd (Finset.mem_range.2 S.hf1) h

omit [Fintype L] hcI in
/-- The action of `x` on the untwisted square commutes with the transpose. -/
theorem actT_zero_transpose {n : ℕ} (ρ : (𝒥).grp →* GL (Fin n) L) (x : kD 𝒥)
    (Y : Matrix (Fin n) (Fin n) L) : actT ρ δ 0 x Yᵀ = (actT ρ δ 0 x Y)ᵀ := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [actT_of, actT_of]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  | add x y hx hy => rw [actT_add, actT_add, hx, hy, Matrix.transpose_add]
  | smul r x hx => rw [actT_smul, actT_smul, hx, Matrix.transpose_smul]

/-- The action of `x` on the twisted product `j`, as an `L`-linear map. -/
noncomputable def actTL {n : ℕ} (ρ : (𝒥).grp →* GL (Fin n) L) (δ : Bool) (j : ℕ) (x : kD 𝒥) :
    Module.End L (Matrix (Fin n) (Fin n) L) where
  toFun := actT ρ δ j x
  map_add' := actT_addY ρ j x
  map_smul' c Y := actT_smulY ρ j x c Y

omit [Fintype L] hcI in
theorem actTL_apply {n : ℕ} (ρ : (𝒥).grp →* GL (Fin n) L) (j : ℕ) (x : kD 𝒥)
    (Y : Matrix (Fin n) (Fin n) L) : actTL ρ δ j x Y = actT ρ δ j x Y := rfl

omit [Fintype L] hcI in
/-- **Every element acts on `T` through `End_{K[x]}(T)`.** -/
theorem actTL_zero_mem {n : ℕ} (ρ : (𝒥).grp →* GL (Fin n) L) (x : kD 𝒥) :
    actTL ρ δ 0 x ∈ sqC L n :=
  mem_sqC.2 fun Y => actT_zero_transpose ρ x Y

omit hcI in
/-- **`End_{K[x]}(T)` lies in `A_ρ`**: every `b` commuting with the transpose is the action on
`T_0` of some `x ∈ F_2[D]` acting as `0` on the twisted products `T_j`, `0 < j < f`. -/
theorem exists_lift (hp : I.p = 2) (S : SqData 𝒥 a L) (b : Module.End L (Matrix (Fin S.n)
    (Fin S.n) L)) (hb : b ∈ sqC L S.n) :
    ∃ x : kD 𝒥, ∀ (j : Fin S.f) (Y : Matrix (Fin S.n) (Fin S.n) L),
      actT S.ρ δ j x Y = if (j : ℕ) = 0 then b Y else 0 := by
  classical
  have henv := @sl_square_envAlg L _ (charP_two_of hp) S.n (by have := S.hn; omega)
  have hb' : b ∈ envAlg (sqRep (slG L S.n)) := by
    rw [henv]
    exact hb
  clear hb
  obtain ⟨x₁, hx₁⟩ := exists_xLam hp S 1
  induction hb' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨h, hh⟩, rfl⟩ := hy
    -- a preimage of `h` for the action `rhoM δ`
    obtain ⟨g, hg⟩ : ∃ g, rhoM 𝒥 S.ρ δ g = (h : Matrix (Fin S.n) (Fin S.n) L) := by
      cases δ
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
    refine ⟨x₁ * MonoidAlgebra.of _ _ g, fun j Y => ?_⟩
    rw [actT_mul, hx₁, actT_of]
    split_ifs with hj
    · rw [one_smul, hj, hg]
      simp only [pow_zero, pow_one]
      rfl
    · rw [zero_smul]
  | zero => exact ⟨0, fun j Y => by unfold actT; simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨x, hx⟩ := hy
    obtain ⟨x', hx'⟩ := hz
    refine ⟨x + x', fun j Y => ?_⟩
    rw [actT_add, hx, hx']
    split_ifs <;> simp
  | smul c y _ hy =>
    obtain ⟨x, hx⟩ := hy
    obtain ⟨xc, hxc⟩ := exists_xLam hp S c
    refine ⟨xc * x, fun j Y => ?_⟩
    rw [actT_mul, hx, hxc]
    split_ifs <;> simp
