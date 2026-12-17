import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.PSys

/-!
# The patterns with at least two pairs: field values in the embedded scalars

The relation between the compatible field-value systems of the projected operators
(`W20PNoFail.PSys`) and the marks with a scalar of `W18Paired.Good2`, in the abstract setting of
`TTI2/Deep/W18Paired/TupMath.lean` (`tensor:projected-pairing-contractions` for
`tensor:projected-pairing-contractions`:
"A nonzero image in that algebra's field quotient would act invertibly on `A_𝒱`, and hence have
rank at least `f(a-r)`"; `tensor:affine-reduction`):

* `rank_ge_of_ne`: an element of an algebra of matrices with a nonzero image in a field quotient
  whose kernel annihilates `need` dimensions has rank at least `need`;
* `lam_of_good2`: if the operator of `ξ` is the scalar `c ∈ 𝕂` up to defect below `a/3`, then
  `λ(ξ) = ε(c)` (for an admissible mark `(ξ, η)` with `a + 3 dim U_v ≤ 3 need`);
* `good2_of_lam`: conversely, if `λ(ξ) = ε(c)` then the operator of `ξ` is the scalar `c` up to
  defect below `a/3` (for `3 ((a - need) + 5 dim U_v) < a`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W20PNoFail

open Matrix Module
open GroupIso.W16Jz (commSub)
open GroupIso.W17Bal (Ten con Setting rank_le_of_ann rank_add_le' rank_sub_le')
open GroupIso.W18Paired (MP Uv Wv Xv Adm pv tAlgP isProj_pv pv_comm exists_op Uof Wof Good2 defect
  isProj_U isProj_X mat_ext_mulVec)
open GroupIso.W17FMaps (exists_inv_image s1)
open GroupIso.W14T23 (annKer)

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {m a b L : ℕ}
  {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) (ZMod p)}
  {B : G →* Matrix (Fin b) (Fin b) (ZMod p)}
  {Jl Jj : Set (Ten (ZMod p) m a b)} {N₀ : Matrix (Fin a) (Fin b) (ZMod p)}

/-- **A nonzero field value acts invertibly on the annihilator** (`tensor:projected-pairing-contractions`): if
`ψ z ≠ 0` for a ring map `ψ` of an algebra of matrices to a finite field whose kernel annihilates
at least `need` dimensions, then `z` has rank at least `need`. -/
theorem rank_ge_of_ne {n : ℕ} {Bs : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
    {K' : Type*} [Field K'] [Finite K'] (ψ : Bs →+* K') {need : ℕ}
    (hn : need ≤ finrank (ZMod p) (annKer Bs ψ)) (z : Bs) (hz : ψ z ≠ 0) :
    need ≤ (z : Matrix (Fin n) (Fin n) (ZMod p)).rank := by
  obtain ⟨y, hy⟩ := exists_inv_image ψ z hz
  have h1 : ψ (1 - y * z) = 0 := by rw [map_sub, map_one, hy, sub_self]
  have hle : annKer Bs ψ ≤ LinearMap.range ((y : Matrix (Fin n) (Fin n) (ZMod p)) *
      (z : Matrix (Fin n) (Fin n) (ZMod p))).mulVecLin := by
    intro w hw
    have := hw _ h1
    simp only [Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at this
    exact ⟨w, by rw [Matrix.mulVecLin_apply]; exact this.symm⟩
  have h2 := Submodule.finrank_mono hle
  have h3 := Matrix.rank_mul_le_right (y : Matrix (Fin n) (Fin n) (ZMod p))
    (z : Matrix (Fin n) (Fin n) (ZMod p))
  unfold Matrix.rank at h3 ⊢
  omega

/-- The range of `1 - P` lies in the kernel subspace `U` of a projection. -/
theorem rank_one_sub_le {n : ℕ} {U X : Submodule (ZMod p) (Fin n → ZMod p)}
    {P : Matrix (Fin n) (Fin n) (ZMod p)} (hP : GroupIso.W18Paired.IsProj U X P)
    (c : Matrix (Fin n) (Fin n) (ZMod p)) : (c * (1 - P)).rank ≤ finrank (ZMod p) U := by
  have hle : LinearMap.range (1 - P).mulVecLin ≤ U := by
    rintro _ ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact (hP w).2
  have h1 := Matrix.rank_mul_le_right c (1 - P)
  have h2 := Submodule.finrank_mono hle
  unfold Matrix.rank at h1 h2 ⊢
  omega

section Val

variable (hS : Setting D A B N₀)
include hS

omit hS in
theorem pp_idem {v : MP (ZMod p) m} (hv : Adm D A Jl Jj N₀ v) :
    pv Jl Jj N₀ v * pv Jl Jj N₀ v = pv Jl Jj N₀ v := by
  have hP := isProj_pv hv
  refine mat_ext_mulVec fun w => ?_
  rw [← Matrix.mulVec_mulVec]
  exact isProj_X hv.disj hP (hP w).1

omit hS in
/-- `P X P - c = P (X - c) P - c (1 - P)` for `c ∈ 𝕂`. -/
theorem pxp_sub {v : MP (ZMod p) m} (hv : Adm D A Jl Jj N₀ v)
    {c X : Matrix (Fin a) (Fin a) (ZMod p)} (hc : c ∈ commSub D A) :
    pv Jl Jj N₀ v * X * pv Jl Jj N₀ v - c =
      pv Jl Jj N₀ v * (X - c) * pv Jl Jj N₀ v - c * (1 - pv Jl Jj N₀ v) := by
  have hcP := pv_comm hv hc
  have hPP := pp_idem hv
  have e : pv Jl Jj N₀ v * c * pv Jl Jj N₀ v = c * pv Jl Jj N₀ v := by
    rw [← hcP, Matrix.mul_assoc, hPP]
  rw [Matrix.mul_sub (pv Jl Jj N₀ v) X c, Matrix.sub_mul, e, Matrix.mul_sub c 1, Matrix.mul_one]
  abel

omit hS in
/-- **The rank of `P (X - c) P` is at most the defect of `X N₀ - c N₀`.** -/
theorem rank_pyp_le {v : MP (ZMod p) m} (hv : Adm D A Jl Jj N₀ v)
    {Y : Matrix (Fin a) (Fin a) (ZMod p)} :
    (pv Jl Jj N₀ v * Y * pv Jl Jj N₀ v).rank ≤
      defect (Uof Jl v.1) (Wof Jj v.1) (Y * N₀) := by
  have hP := isProj_pv hv
  have hle : LinearMap.range (pv Jl Jj N₀ v * Y * pv Jl Jj N₀ v).mulVecLin ≤
      ((Wof Jj v.1).map (Y * N₀).mulVecLin ⊔ Uof Jl v.1).map (pv Jl Jj N₀ v).mulVecLin := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, hu, hu'⟩ := (hP w).1
    refine ⟨(Y * N₀) *ᵥ u, Submodule.mem_sup_left ⟨u, (Submodule.mem_inf.1 hu).1, rfl⟩, ?_⟩
    simp only [Matrix.mulVecLin_apply] at hu' ⊢
    have e : (pv Jl Jj N₀ v * Y * pv Jl Jj N₀ v) *ᵥ w =
        pv Jl Jj N₀ v *ᵥ (Y *ᵥ (pv Jl Jj N₀ v *ᵥ w)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e, ← hu']
    simp only [Matrix.mulVec_mulVec]
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_map_le (pv Jl Jj N₀ v).mulVecLin
    ((Wof Jj v.1).map (Y * N₀).mulVecLin ⊔ Uof Jl v.1)
  unfold Matrix.rank defect
  omega

/-- **A scalar up to small defect gives the embedded value** (`tensor:projected-pairing-contractions`): for an
admissible mark `v = (ξ, η)` with `a + 3 dim U_v ≤ 3 need`, if `3 defect(T(ξ) - c N₀) < a` with
`c ∈ 𝕂`, then `λ(ξ) = ε(c)`. -/
theorem lam_of_good2 {need : ℕ} {T : Ten (ZMod p) m a b}
    {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))} (hK : IsField K)
    {ε : commSub D A →+* K} {lam : (Fin m → ZMod p) → Matrix (Fin L) (Fin L) (ZMod p)}
    (hsys : PSys D A Jl Jj N₀ need T K ε lam) {v : MP (ZMod p) m} (hv : Adm D A Jl Jj N₀ v)
    {c : Matrix (Fin a) (Fin a) (ZMod p)} (hc : c ∈ commSub D A)
    (hg : Good2 Jl Jj N₀ T v.1 c) (hnum : a + 3 * finrank (ZMod p) (Uv Jl v) ≤ 3 * need) :
    lam v.1 = ((ε ⟨c, hc⟩ : K) : Matrix (Fin L) (Fin L) (ZMod p)) := by
  let _ : Field K := hK.toField
  have : Finite K := Subtype.finite
  obtain ⟨ψ, hF, -, hD, hcd⟩ := hsys (s1 v) (admV_s1 hS hv)
  obtain ⟨X, hX⟩ := exists_op hS (con T v.1)
  set P := pv Jl Jj N₀ v with hPdef
  have hP := isProj_pv hv
  let d : tAlgP D A Jl Jj N₀ T (s1 v) := ⟨P * X * P, d_mem (V := s1 v) 0 hX⟩
  let cc : tAlgP D A Jl Jj N₀ T (s1 v) := ⟨c, comm_mem hc⟩
  have hz : ψ (d - cc) = 0 := by
    by_contra hne
    have h1 := rank_ge_of_ne ψ hcd _ hne
    have e : ((d - cc : tAlgP D A Jl Jj N₀ T (s1 v)) : Matrix (Fin a) (Fin a) (ZMod p)) =
        P * (X - c) * P - c * (1 - P) := pxp_sub hv hc
    rw [e] at h1
    have h2 := rank_sub_le' (P * (X - c) * P) (c * (1 - P))
    have h3 := rank_pyp_le hv (Y := X - c)
    have h4 := rank_one_sub_le hP c
    have hY : (X - c) * N₀ = con T v.1 - c * N₀ := by rw [Matrix.sub_mul, hX]
    rw [hY, ← hPdef] at h3
    rw [← hPdef] at h4
    unfold Good2 at hg
    have h5 : finrank (ZMod p) (Uv Jl v) = finrank (ZMod p)
        (GroupIso.W18Paired.Uv Jl v) := rfl
    omega
  have h1 : ψ d = ψ cc := by rw [map_sub, sub_eq_zero] at hz; exact hz
  have hd : ((ψ d : K) : Matrix (Fin L) (Fin L) (ZMod p)) = lam v.1 := hD d 0 X hX rfl
  rw [← hd, h1, hF cc hc]

/-- `a = b` in the setting: `N₀` is bijective. -/
theorem a_eq_b : a = b := by
  have hinj : Function.Injective N₀.mulVec := GroupIso.W16Jz.ker_bot hS.irrB hS.mem hS.ne
  have hsurj := range_N₀ hS
  have h1 := LinearMap.finrank_range_add_finrank_ker N₀.mulVecLin
  have hk : LinearMap.ker N₀.mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 hinj
  rw [hk, hsurj, finrank_bot, finrank_top, finrank_fin_fun, finrank_fin_fun] at h1
  omega

/-- **An embedded value gives a scalar up to small defect** (`tensor:affine-reduction`): for an
admissible mark `v = (ξ, η)` with `3 ((a - need) + 5 dim U_v) < a`, if `λ(ξ) = ε(c)` with
`c ∈ 𝕂`, then `3 defect(T(ξ) - c N₀) < a`. -/
theorem good2_of_lam {need : ℕ} {T : Ten (ZMod p) m a b}
    {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))}
    {ε : commSub D A →+* K} {lam : (Fin m → ZMod p) → Matrix (Fin L) (Fin L) (ZMod p)}
    (hsys : PSys D A Jl Jj N₀ need T K ε lam) {v : MP (ZMod p) m} (hv : Adm D A Jl Jj N₀ v)
    {c : Matrix (Fin a) (Fin a) (ZMod p)} (hc : c ∈ commSub D A)
    (he : lam v.1 = ((ε ⟨c, hc⟩ : K) : Matrix (Fin L) (Fin L) (ZMod p)))
    (hnum : 3 * ((a - need) + 5 * finrank (ZMod p) (Uv Jl v)) < a) :
    Good2 Jl Jj N₀ T v.1 c := by
  obtain ⟨ψ, hF, -, hD, hcd⟩ := hsys (s1 v) (admV_s1 hS hv)
  obtain ⟨X, hX⟩ := exists_op hS (con T v.1)
  set P := pv Jl Jj N₀ v with hPdef
  have hP := isProj_pv hv
  let d : tAlgP D A Jl Jj N₀ T (s1 v) := ⟨P * X * P, d_mem (V := s1 v) 0 hX⟩
  let cc : tAlgP D A Jl Jj N₀ T (s1 v) := ⟨c, comm_mem hc⟩
  have hz : ψ (d - cc) = 0 := by
    have hd : ((ψ d : K) : Matrix (Fin L) (Fin L) (ZMod p)) = lam v.1 := hD d 0 X hX rfl
    have h1 : ψ d = ψ cc := Subtype.ext (by rw [hd, he, hF cc hc])
    rw [map_sub, h1, sub_self]
  -- the rank of `P X P - c`
  have hr : ((d - cc : tAlgP D A Jl Jj N₀ T (s1 v)) : Matrix (Fin a) (Fin a) (ZMod p)).rank ≤
      a - need := rank_le_of_ann (W := annKer _ ψ) (fun w hw => hw _ hz) hcd
  have e : ((d - cc : tAlgP D A Jl Jj N₀ T (s1 v)) : Matrix (Fin a) (Fin a) (ZMod p)) =
      P * (X - c) * P - c * (1 - P) := pxp_sub hv hc
  rw [e] at hr
  -- `rank (P Y P) ≤ (a - need) + u`
  have hPYP : (P * (X - c) * P).rank ≤ (a - need) + finrank (ZMod p) (Uv Jl v) := by
    have e2 : P * (X - c) * P = (P * (X - c) * P - c * (1 - P)) + c * (1 - P) := by abel
    have h1 := rank_add_le' (P * (X - c) * P - c * (1 - P)) (c * (1 - P))
    rw [← e2] at h1
    have h2 := rank_one_sub_le hP c
    rw [← hPdef] at h2
    omega
  set Y := X - c with hYdef
  set u := finrank (ZMod p) (Uv Jl v) with hu
  -- dimensions of `X_v` and `U_v`
  have hXU : finrank (ZMod p) (Uv Jl v) + finrank (ZMod p) (Xv Jj N₀ v) = a := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (Uv Jl v) (Xv Jj N₀ v)
    rw [hv.sup, hv.disj, finrank_top, finrank_bot, finrank_fin_fun] at this
    omega
  have hab : a = b := a_eq_b hS
  have hinj : Function.Injective N₀.mulVecLin := GroupIso.W16Jz.ker_bot hS.irrB hS.mem hS.ne
  -- the codimension of `W_ξ`
  have hWv : Wv Jj v ≤ Wof Jj v.1 := inf_le_left
  have hW1 : finrank (ZMod p) (Xv Jj N₀ v) ≤ finrank (ZMod p) (Wof Jj v.1) := by
    have := Submodule.finrank_mono hWv
    have e3 : finrank (ZMod p) (Xv Jj N₀ v) = finrank (ZMod p) (Wv Jj v) :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (Wv Jj v))).symm
    omega
  -- the image of `W_ξ`
  have hUξ : Uof Jl v.1 ≤ Uv Jl v := le_sup_left
  have hmap : (Wof Jj v.1).map (Y * N₀).mulVecLin ≤
      ((Xv Jj N₀ v).map Y.mulVecLin).map P.mulVecLin ⊔ Uv Jl v ⊔
        (Uv Jl v).map Y.mulVecLin := by
    rintro _ ⟨w, -, rfl⟩
    -- `N₀ w = x + u` with `x ∈ X_v`, `u ∈ U_v`
    have hw : N₀ *ᵥ w ∈ Xv Jj N₀ v ⊔ Uv Jl v := by rw [sup_comm, hv.sup]; trivial
    obtain ⟨x, hx, u', hu', hxu⟩ := Submodule.mem_sup.1 hw
    have hYw : (Y * N₀).mulVecLin w = (P *ᵥ (Y *ᵥ x) + (Y *ᵥ x - P *ᵥ (Y *ᵥ x))) + Y *ᵥ u' := by
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, ← hxu, Matrix.mulVec_add]
      abel
    rw [hYw]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨Y *ᵥ x, ⟨x, hx, rfl⟩, rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right ((hP _).2))
    · exact Submodule.mem_sup_right ⟨u', hu', rfl⟩
  have hrPYP : finrank (ZMod p) (((Xv Jj N₀ v).map Y.mulVecLin).map P.mulVecLin) ≤
      (P * Y * P).rank := by
    unfold Matrix.rank
    refine Submodule.finrank_mono ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    simp only [Matrix.mulVecLin_apply]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, isProj_X hv.disj hP hx]
  have hsum := Submodule.finrank_add_le_finrank_add_finrank
    (((Xv Jj N₀ v).map Y.mulVecLin).map P.mulVecLin ⊔ Uv Jl v) ((Uv Jl v).map Y.mulVecLin)
  have hsum2 := Submodule.finrank_add_le_finrank_add_finrank
    (((Xv Jj N₀ v).map Y.mulVecLin).map P.mulVecLin) (Uv Jl v)
  have hYU := Submodule.finrank_map_le Y.mulVecLin (Uv Jl v)
  have hm1 := Submodule.finrank_mono (sup_le hmap (hUξ.trans (le_sup_right.trans le_sup_left)) :
    (Wof Jj v.1).map (Y * N₀).mulVecLin ⊔ Uof Jl v.1 ≤
      ((Xv Jj N₀ v).map Y.mulVecLin).map P.mulVecLin ⊔ Uv Jl v ⊔ (Uv Jl v).map Y.mulVecLin)
  have hYN : Y * N₀ = con T v.1 - c * N₀ := by rw [hYdef, Matrix.sub_mul, hX]
  unfold Good2 defect
  rw [← hYN]
  have hWb : finrank (ZMod p) (Wof Jj v.1) ≤ b := by
    have := Submodule.finrank_le (Wof Jj v.1)
    rwa [finrank_fin_fun] at this
  omega

end Val

end GroupIso.W20PNoFail
