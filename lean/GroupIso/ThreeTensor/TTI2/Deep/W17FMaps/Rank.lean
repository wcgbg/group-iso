import GroupIso.ThreeTensor.TTI2.Deep.W17FMaps.Uniq
import GroupIso.ThreeTensor.TTI2.Deep.G6.W13Cover.Arg

/-!
# The zero set of a field-value map: `(tensor:T3-zero-rank)`

`(tensor:T3-zero-rank)` (`tensor:ordinary-field-maps`) for a compatible field-value system
(`W17FMaps.CompSys`): "If `λ_T(v) = 0`, `O(v)` kills `U_v`. Otherwise it acts invertibly on `U_v`,
which is a module for the field quotient. Since `dim_𝔽 U_v ≥ a - r`, this proves
`λ_T(v) = 0 ⟺ rank C_v(T) ≤ f r ≤ n/32`."

* `rank_of_compSys`: for a compatible system with annihilators of dimension at least `c`, a zero
  value gives `rank O(v) + c ≤ n` and a nonzero value gives `c ≤ rank O(v)`.
* `irredD_of_tIn`, `endD_inv`, `fDeg_mul_aDim`: on an input of the tensor reductions, `A₂` is
  irreducible under `D` (`tensor:T2-proof`), so `𝔽 = End_D(A₂)` is a division ring (Schur) and
  `dim A₂ = f a` (`A₂` is an `𝔽`-vector space).
* `rank_opO`: `rank O(v) = rank C_v(T)` (the pairing `ι` is a bijection).
* `zero_rank`: `(tensor:T3-zero-rank)` in the form `λ(v) = 0 ⟺ 32 rank C_v(T) ≤ dim A₂`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W17FMaps

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (contr)
open GroupIso.W12Glue (TIn)
open GroupIso.W13T (sameType)
open GroupIso.W14T23 (endD actA2 opO algB Passes fDeg aDim rDef annKer pairN dT dT' sqM)

/-! ### The rank of an operator from its field value -/

section Abstract

variable {p : ℕ} [Fact p.Prime] {n L : ℕ} {Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
  {V : Type*} [Zero V] {O : V → Matrix (Fin n) (Fin n) (ZMod p)} {c : ℕ}
  {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))}

/-- `rank M + dim ker M = n`. -/
theorem rank_add_finrank_ker (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    M.rank + finrank (ZMod p) (LinearMap.ker M.mulVecLin) = n := by
  have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at this
  rw [Matrix.rank]
  exact this

/-- **The rank of an operator from its field value** (`tensor:ordinary-field-maps`): if `λ(v) = 0`, then
`O(v)` kills the annihilator `U_v`, so `rank O(v) + c ≤ n`; otherwise `O(v)` acts invertibly on
`U_v`, so `c ≤ rank O(v)`. -/
theorem rank_of_compSys (hK : IsField K) {ε : Fd →+* K} {lam : V → Matrix (Fin L) (Fin L) (ZMod p)}
    (h : CompSys Fd O c K ε lam) {v : V} (hv : v ≠ 0) :
    (lam v = 0 → (O v).rank + c ≤ n) ∧ (lam v ≠ 0 → c ≤ (O v).rank) := by
  let _ : Field K := hK.toField
  have : Finite K := Subtype.finite
  obtain ⟨ψ, -, hO, hc⟩ := h (s1 v) (s1_ne hv)
  let x : bAlg Fd O (s1 v) := ⟨O v, op_mem_bAlg (s1 v) 0⟩
  have hx : ((ψ x : K) : Matrix (Fin L) (Fin L) (ZMod p)) = lam v := hO x 0 rfl
  set U := annKer (bAlg Fd O (s1 v)) ψ
  have hk := rank_add_finrank_ker (O v)
  constructor
  · intro h0
    have hψ : ψ x = 0 := Subtype.ext (by rw [hx, h0]; rfl)
    have hle : U ≤ LinearMap.ker (O v).mulVecLin := fun u hu => by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      exact hu x hψ
    have := Submodule.finrank_mono hle
    omega
  · intro h0
    have hψ : ψ x ≠ 0 := fun e => h0 (by rw [← hx, e]; rfl)
    obtain ⟨y, hy⟩ := exists_inv_image ψ x hψ
    have hbot : U ⊓ LinearMap.ker (O v).mulVecLin = ⊥ := by
      refine eq_bot_iff.2 fun u hu => ?_
      obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.1 hu
      rw [LinearMap.mem_ker, mulVecLin_apply] at hu2
      have h1y : ψ (1 - y * x) = 0 := by rw [map_sub, map_one, hy, sub_self]
      have := hu1 _ h1y
      simp only [Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul, sub_mulVec,
        one_mulVec, ← mulVec_mulVec] at this
      rw [show ((x : bAlg Fd O (s1 v)) : Matrix (Fin n) (Fin n) (ZMod p)) = O v from rfl, hu2,
        mulVec_zero, sub_zero] at this
      rw [this]; exact Submodule.zero_mem _
    have hs := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker (O v).mulVecLin)
    rw [hbot, finrank_bot, add_zero] at hs
    have hle := Submodule.finrank_le (U ⊔ LinearMap.ker (O v).mulVecLin)
    rw [Module.finrank_fin_fun] at hle
    omega

end Abstract

/-! ### `𝔽 = End_D(A₂)` is a division ring -/

section Schur

variable {R : TRoot} {C : ℕ} {g : CallSt} [Fact (pOf g).Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}

/-- **On an input of the tensor reductions, `A₂` is irreducible under `D`** (`tensor:T2-proof`:
"The current argument is one natural module for the selected classical product `D`"; for
`C ≥ lcC1`, from `W13Cover.arg_D` with the exit of Step G2 and the multiplicity one of Step G5;
the same proof as `W14T23.irredD_of_tIn`, which lies above this file in the import order). -/
theorem irredD_of_tIn (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp g.1.field.p) ρ) : GroupIso.W13T.IrredD C g ρ := by
  have hmult : ∀ sg w, GroupIso.W6Deep.locK g.1 1 = some (sg, w) → w.length < 2 := by
    intro sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hT.exit 1 (by norm_num)
    exact hT.np 1 (by norm_num) ⟨sg, w, hloc, hcls, hbig, by omega⟩
  obtain ⟨hD, -⟩ := GroupIso.W13Cover.arg_D hT.tinv (by norm_num : (1 : ℕ) < 3)
    (hT.irr 1 (by norm_num)) (hT.prim 1 (by norm_num)) hC hT.init (hT.exit 1 (by norm_num))
    hmult hρ
  intro W hW
  refine hD W fun h hh v hv => ?_
  exact hW h hh ⟨v, hv, rfl⟩

theorem inv_rho' (i : ℕ) (h : g.1.H) : (ρ i h)⁻¹ = ρ i h⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])

/-- **Schur's lemma for `𝔽 = End_D(A₂)`**: a nonzero element is invertible, with inverse in `𝔽`. -/
theorem endD_inv (hD : GroupIso.W13T.IrredD C g ρ) {X : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1))
    (ZMod (pOf g))} (hX : X ∈ endD g ρ C) (h0 : X ≠ 0) : X * X⁻¹ = 1 ∧ X⁻¹ * X = 1 ∧ X⁻¹ ∈ endD g ρ C := by
  rw [endD, Subalgebra.mem_centralizer_iff] at hX
  -- `Xᵀ` commutes with `ρ₁(h)`, `h ∈ D̂`
  have hc : ∀ h ∈ GroupIso.W12Cubic.Dh C g ρ, Xᵀ * ρ 1 h = ρ 1 h * Xᵀ := by
    intro h hh
    have := hX _ ⟨h⁻¹, (GroupIso.W12Cubic.Dh C g ρ).inv_mem hh, rfl⟩
    rw [actA2, inv_rho', inv_inv] at this
    have := congrArg Matrix.transpose this
    rw [transpose_mul, transpose_mul, transpose_transpose] at this
    exact this
  -- the kernel of `Xᵀ` is invariant
  have hker := hD (LinearMap.ker (Matrix.toLin' Xᵀ)) fun h hh => by
    rintro _ ⟨w, hw, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply] at hw ⊢
    rw [mulVec_mulVec, hc h hh, ← mulVec_mulVec, hw, mulVec_zero]
  rcases hker with hb | ht
  · have hinj : Function.Injective (Matrix.toLin' Xᵀ) := LinearMap.ker_eq_bot.1 hb
    have hdet : IsUnit Xᵀ.det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      exact (Matrix.mulVec_injective_iff_isUnit).1 hinj
    rw [det_transpose] at hdet
    refine ⟨mul_nonsing_inv X hdet, nonsing_inv_mul X hdet, ?_⟩
    rw [endD, Subalgebra.mem_centralizer_iff]
    intro Y hY
    have e := hX Y hY
    calc Y * X⁻¹ = X⁻¹ * (X * Y) * X⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul X hdet, Matrix.one_mul]
      _ = X⁻¹ * (Y * X) * X⁻¹ := by rw [e]
      _ = X⁻¹ * Y := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv X hdet, Matrix.mul_one]
  · exfalso
    apply h0
    have : Matrix.toLin' Xᵀ = 0 := LinearMap.ker_eq_top.1 ht
    have hXt : Xᵀ = 0 := Matrix.toLin'.injective (by rw [this, map_zero])
    rw [← transpose_transpose X, hXt, transpose_zero]

/-- **`dim A₂ = f a`**: `A₂` is a vector space over the division ring `𝔽 = End_D(A₂)`, so
`f = [𝔽 : F_p]` divides `dim A₂` (`tensor:T2-proof`: `n = f a`). -/
theorem fDeg_mul_aDim (hD : GroupIso.W13T.IrredD C g ρ) (hpos : 0 < g.1.d 1) :
    0 < fDeg g ρ C ∧ fDeg g ρ C * aDim g ρ C = g.1.d 1 := by
  classical
  set E := endD g ρ C
  have : Nontrivial E := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h1 : ((1 : E) : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) = 0 := by
      rw [← h]; rfl
    have := congrFun (congrFun h1 ⟨0, hpos⟩) ⟨0, hpos⟩
    simp at this
  let _ : DivisionRing E := DivisionRing.ofIsUnitOrEqZero fun x => by
    by_cases hx : x = 0
    · exact Or.inr hx
    · left
      have hx0 : (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) ≠ 0 := fun e =>
        hx (Subtype.ext e)
      obtain ⟨h1, h2, hm⟩ := endD_inv hD x.2 hx0
      exact ⟨⟨x, ⟨_, hm⟩, Subtype.ext h1, Subtype.ext h2⟩, rfl⟩
  -- `A₂` as a module over `𝔽`
  let φ : E →+* Module.End (ZMod (pOf g)) (Fin (g.1.d 1) → ZMod (pOf g)) :=
    { toFun := fun x => Matrix.toLin' (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g)))
      map_one' := by simp only [Subalgebra.coe_one, Matrix.toLin'_one]; rfl
      map_mul' := fun x y => by simp only [Subalgebra.coe_mul, Matrix.toLin'_mul]; rfl
      map_zero' := by simp
      map_add' := fun x y => by simp }
  let _ : Module E (Fin (g.1.d 1) → ZMod (pOf g)) := Module.compHom _ φ
  have _ : IsScalarTower (ZMod (pOf g)) E (Fin (g.1.d 1) → ZMod (pOf g)) := by
    refine ⟨fun r x v => ?_⟩
    show Matrix.toLin' ((r • x : E) : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) v =
      r • Matrix.toLin' (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) v
    rw [Subalgebra.coe_smul, map_smul]
    rfl
  have : Module.Finite E (Fin (g.1.d 1) → ZMod (pOf g)) :=
    Module.Finite.of_restrictScalars_finite (ZMod (pOf g)) E _
  have hmul := Module.finrank_mul_finrank (ZMod (pOf g)) E (Fin (g.1.d 1) → ZMod (pOf g))
  rw [Module.finrank_fin_fun] at hmul
  have hf : fDeg g ρ C = finrank (ZMod (pOf g)) E := rfl
  have hfpos : 0 < fDeg g ρ C := by rw [hf]; exact Module.finrank_pos
  refine ⟨hfpos, ?_⟩
  rw [GroupIso.W14T23.aDim, ← hmul, ← hf, Nat.mul_div_cancel_left _ hfpos]

end Schur

/-! ### `(tensor:T3-zero-rank)` -/

section ZeroRank

/-- `sqM rfl` is the identity. -/
theorem sqM_rfl {K : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : sqM rfl M = M := by
  ext i j; rfl

/-- A full-rank square matrix has a unit determinant. -/
theorem isUnit_det_of_rank {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (h : A.rank = n) : IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  exact Matrix.mulVec_surjective_iff_rank_eq_card.2 (by rw [h, Fintype.card_fin])

/-- **`rank O(v) = rank C_v(T)`**: the pairing `ι` (`λ ↦ Nᵀ λ`) is a bijection. -/
theorem rank_opO {K : Type*} [Field K] {n m : ℕ} (hnm : n = m) (N Cv : Matrix (Fin n) (Fin m) K)
    (hN : N.rank = n) : (opO N Cv).rank = Cv.rank := by
  subst hnm
  rw [opO, dite_eq_left rfl, sqM_rfl, sqM_rfl]
  have hu : IsUnit Nᵀ.det := isUnit_det_of_rank _ (by rw [Matrix.rank_transpose, hN])
  rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det _ hu),
    Matrix.rank_transpose]

/-- The arithmetic of `(tensor:T3-zero-rank)`, with `r = ⌊a/32⌋`: `f r ≤ f a / 32` and
`32 f (a - r) > f a`. -/
theorem zr_arith (f a k : ℕ) (hf : 0 < f) (ha : 0 < a) :
    (k + f * (a - a / 32) ≤ f * a → 32 * k ≤ f * a) ∧ (f * (a - a / 32) ≤ k → f * a < 32 * k) ∧
      f * a < 2 * (f * (a - a / 32)) := by
  have h32 : 32 * (a / 32) ≤ a := Nat.mul_div_le a 32
  set r := a / 32
  have hra : r ≤ a := by omega
  have e : f * (a - r) = f * a - f * r := Nat.mul_sub f a r
  have h1 : 32 * (f * r) ≤ f * a := by nlinarith
  have hfr : f * r ≤ f * a := Nat.mul_le_mul_left f hra
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · rw [e] at h; omega
  · rw [e] at h
    have : f * a < 32 * (f * a - f * r) := by
      have : f ≤ f * a := Nat.le_mul_of_pos_right f ha
      omega
    omega
  · rw [e]
    have : f ≤ f * a := Nat.le_mul_of_pos_right f ha
    omega

variable {R : TRoot} {C : ℕ} {g : CallSt} [Fact (pOf g).Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}

/-- The pairing recorded by Step T0 is a `D`-invariant bijection `A₂ → A₃^*`
(`W13T.sameType_some`). -/
theorem pairN_facts (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C) (hs : sameType C g.1 ≠ none)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) :
    g.1.d 1 = g.1.d 2 ∧ (pairN C g).rank = g.1.d 1 ∧
      ∀ x ∈ GroupIso.W12Cubic.Dh C g ρ, ρ 1 x * pairN C g * (ρ 2 x)ᵀ = pairN C g := by
  obtain ⟨η, hη⟩ := Option.ne_none_iff_exists'.1 hs
  have := GroupIso.W13T.sameType_some hT.tinv hC hρ hT.irr hη
  rw [pairN, hη]
  exact this

/-- The threshold `c = f (a - r)` of Step T2 exceeds half of `dim A₂`. -/
theorem two_c (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) :
    g.1.d 1 < 2 * (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) := by
  obtain ⟨hf, hfa⟩ := fDeg_mul_aDim (irredD_of_tIn hT hC hρ) (hT.pos 1 (by norm_num))
  have ha : 0 < aDim g ρ C := by
    rcases Nat.eq_zero_or_pos (aDim g ρ C) with h | h
    · have := hT.pos 1 (by norm_num); rw [h, mul_zero] at hfa; omega
    · exact h
  have := (zr_arith _ _ 0 hf ha).2.2
  rw [hfa] at this
  exact this

/-- **`(tensor:T3-zero-rank)`** (`tensor:ordinary-field-maps`) for a compatible field-value system of a
tensor `X` on an input of the tensor reductions with the same type: `λ(v) = 0` exactly when
`32 rank C_v(X) ≤ dim A₂`. -/
theorem zero_rank (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C) (hs : sameType C g.1 ≠ none)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {L : ℕ}
    {K : Subalgebra (ZMod (pOf g)) (Matrix (Fin L) (Fin L) (ZMod (pOf g)))} (hK : IsField K)
    {ε : endD g ρ C →+* K} {lam : (Fin (g.1.d 0) → ZMod (pOf g)) → Matrix (Fin L) (Fin L) (ZMod (pOf g))}
    (hlam0 : lam 0 = 0) (X : Fin (shapeDim g.1.d rootShape) → ZMod (pOf g))
    (h : CompSys (endD g ρ C) (fun v => opO (pairN C g) (contr g.1.d v X))
      (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) K ε lam)
    (v : Fin (g.1.d 0) → ZMod (pOf g)) :
    lam v = 0 ↔ 32 * (contr g.1.d v X).rank ≤ g.1.d 1 := by
  by_cases hv : v = 0
  · subst hv
    rw [hlam0, GroupIso.W11DeepT.contr_zero_left, Matrix.rank_zero]
    simp
  obtain ⟨hd, hN, -⟩ := pairN_facts hT hC hs hρ
  obtain ⟨hf, hfa⟩ := fDeg_mul_aDim (irredD_of_tIn hT hC hρ) (hT.pos 1 (by norm_num))
  have ha : 0 < aDim g ρ C := by
    rcases Nat.eq_zero_or_pos (aDim g ρ C) with h | h
    · have := hT.pos 1 (by norm_num); rw [h, mul_zero] at hfa; omega
    · exact h
  obtain ⟨h1, h2⟩ := rank_of_compSys hK h hv
  rw [rank_opO hd _ _ hN] at h1 h2
  have ar := zr_arith (fDeg g ρ C) (aDim g ρ C) (contr g.1.d v X).rank hf ha
  rw [hfa] at ar
  constructor
  · intro h0
    exact ar.1 (h1 h0)
  · intro hle
    by_contra h0
    have := ar.2.1 (h2 h0)
    omega

end ZeroRank

end GroupIso.W17FMaps
