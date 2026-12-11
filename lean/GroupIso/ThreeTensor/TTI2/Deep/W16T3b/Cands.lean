import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.Frob
import GroupIso.Algo.FpLinAlg.Spec

/-!
# Step T3(b): the candidate actions on `A₁` from the field-value maps

Step T3(b) of Algorithm `tensor:algorithm` (`tensor:T3`) and the injective case of
`tensor:g7-field-value-exits`: "For each map `ψ : z ↦ κ z^{p^j}`, with
`κ ∈ 𝔽^×` and `0 ≤ j < [𝕂_T : F_p]`, match `λ_{T'} h_{A₁} = ψ λ_T`. Injectivity fixes the action
on `A₁`."

The field `𝕂` is represented by `L × L` matrices over `F_p` (a subalgebra which is a field), a
field-value map `λ : A₁ → 𝕂` by the listed images `λ(e₁), …, λ(e_a)` of the unit vectors
(`lamM`), and the scalars `κ` by a list. For each `κ` and `j`, the candidate action `M` solves
`λ_{T'}(M eᵢ) = κ λ_T(eᵢ)^{p^j}` for every `i`, a linear system over `F_p` (`candOf`). If
`λ_T` is injective and a tensor solution `h` satisfies `λ_{T'} ∘ h = ψ ∘ λ_T` (the covariance
`(tensor:T3-covariance)`, `tensor:T3-covariance`), then `λ_{T'}` is injective too, so the
candidate of `ψ` is the action of `h` (`candsOf_spec`).

* `lamM`: the linear map `A₁ → Mat_L(F_p)` with the listed images of the unit vectors.
* `colsM`, `flatM`, `sys_iff`: the linear system `Σ_k x_k X_k = Y` for listed matrices.
* `candOf`, `candsOf`: the candidates; `candsOf_spec`: their correctness;
  `candsOf_polyTime`: polynomial time.

Not a numbered environment; all proved.
-/

namespace GroupIso.W16T3b

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg2.FpA (matMulP elt decMat_matMulP decFp_eq_elt getD_map_range)
open QTMTInst (encFMat encFVec)

/-! ### Field-value maps given by listed images -/

/-- The linear map `A₁ → Mat_L(F_p)`, `v ↦ Σ_i v_i Xᵢ`, for listed matrices `Xᵢ`. -/
noncomputable def lamM (p L d0 : ℕ) (Ls : List FMat) (v : Fin d0 → ZMod p) :
    Matrix (Fin L) (Fin L) (ZMod p) :=
  ∑ i : Fin d0, v i • decMat (decFp p) L L (Ls.getD i [])

theorem lamM_sub (p L d0 : ℕ) (Ls : List FMat) (u v : Fin d0 → ZMod p) :
    lamM p L d0 Ls (u - v) = lamM p L d0 Ls u - lamM p L d0 Ls v := by
  simp only [lamM, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem lamM_add (p L d0 : ℕ) (Ls : List FMat) (u v : Fin d0 → ZMod p) :
    lamM p L d0 Ls (u + v) = lamM p L d0 Ls u + lamM p L d0 Ls v := by
  simp only [lamM, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem lamM_smul (p L d0 : ℕ) (Ls : List FMat) (c : ZMod p) (v : Fin d0 → ZMod p) :
    lamM p L d0 Ls (c • v) = c • lamM p L d0 Ls v := by
  simp only [lamM, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem lamM_zero (p L d0 : ℕ) (Ls : List FMat) : lamM p L d0 Ls 0 = 0 := by
  simp [lamM]

theorem lamM_single (p L d0 : ℕ) (Ls : List FMat) (i : Fin d0) :
    lamM p L d0 Ls (Pi.single i 1) = decMat (decFp p) L L (Ls.getD i []) := by
  rw [lamM, Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_smul]

theorem lamM_apply (p L d0 : ℕ) (Ls : List FMat) (v : Fin d0 → ZMod p) (a b : Fin L) :
    lamM p L d0 Ls v a b = ∑ k : Fin d0, v k * decMat (decFp p) L L (Ls.getD k []) a b := by
  simp only [lamM, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-! ### Linear systems in listed matrices -/

/-- The `L² × |Xs|` matrix whose columns are the flattened matrices `Xs`. -/
def colsM (L : ℕ) (Xs : List FMat) : FMat :=
  (List.range (L * L)).map fun r => Xs.map fun X => [elt X (r / L) (r % L)]

/-- The flattened matrix `Y`. -/
def flatM (L : ℕ) (Y : FMat) : FVec := (List.range (L * L)).map fun r => [elt Y (r / L) (r % L)]

section Sys

variable {p : ℕ}

theorem div_mod_fpe {L : ℕ} (a b : Fin L) :
    ((finProdFinEquiv (a, b) : Fin (L * L)) : ℕ) / L = a ∧
      ((finProdFinEquiv (a, b) : Fin (L * L)) : ℕ) % L = b := by
  rw [finProdFinEquiv_apply_val]
  have hb := b.2
  constructor
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

theorem decMat_colsM {L d0 : ℕ} (Xs : List FMat) (a b : Fin L) (k : Fin d0) :
    decMat (decFp p) (L * L) d0 (colsM L Xs) (finProdFinEquiv (a, b)) k =
      decMat (decFp p) L L (Xs.getD k []) a b := by
  obtain ⟨h1, h2⟩ := div_mod_fpe a b
  simp only [decMat, colsM]
  rw [getD_map_range _ _ (finProdFinEquiv (a, b)).2, h1, h2]
  by_cases hk : (k : ℕ) < Xs.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      List.getD_eq_getElem _ _ hk]
    rfl
  · have h1 : Xs.getD k [] = [] := List.getD_eq_default _ _ (by omega)
    rw [h1, List.getD_eq_default _ _ (by simpa using hk)]
    rfl

theorem decVec_flatM {L : ℕ} (Y : FMat) (a b : Fin L) :
    decVec (decFp p) (L * L) (flatM L Y) (finProdFinEquiv (a, b)) = decMat (decFp p) L L Y a b := by
  obtain ⟨h1, h2⟩ := div_mod_fpe a b
  simp only [decVec, flatM, decMat]
  rw [getD_map_range _ _ (finProdFinEquiv (a, b)).2, h1, h2]
  rfl

/-- **The linear system of listed matrices**: `x` solves the system of `colsM L Xs` and
`flatM L Y` exactly when `Σ_k x_k Xs_k = Y`. -/
theorem sys_iff (L d0 : ℕ) (Xs : List FMat) (Y : FMat) (x : Fin d0 → ZMod p) :
    decMat (decFp p) (L * L) d0 (colsM L Xs) *ᵥ x = decVec (decFp p) (L * L) (flatM L Y) ↔
      lamM p L d0 Xs x = decMat (decFp p) L L Y := by
  have key : ∀ a b : Fin L, (decMat (decFp p) (L * L) d0 (colsM L Xs) *ᵥ x)
      (finProdFinEquiv (a, b)) = lamM p L d0 Xs x a b := by
    intro a b
    rw [lamM_apply]
    simp only [mulVec, dotProduct, decMat_colsM]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  constructor
  · intro h
    ext a b
    rw [← key, h, decVec_flatM]
  · intro h
    funext r
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective r
    rw [key, decVec_flatM, h]

end Sys

/-! ### The candidates -/

/-- The target `κ X^{p^j}`. -/
def targ (p L : ℕ) (κ X : FMat) (j : ℕ) : FMat := matMulP p L κ (frobL p L X j)

/-- **The candidate action of `ψ : z ↦ κ z^{p^j}`**: for each unit vector `eᵢ` of `A₁`, a solution
`M eᵢ` of `λ_{T'}(M eᵢ) = κ λ_T(eᵢ)^{p^j}`. -/
noncomputable def candOf (p L d0 : ℕ) (lT lT' : List FMat) (κ : FMat) (j : ℕ) : List FVec :=
  (List.range d0).map fun i =>
    (FpLA.solve p (L * L) d0 (colsM L lT') (flatM L (targ p L κ (lT.getD i []) j))).getD []

/-- **The candidate actions of Step T3(b)** (`tensor:T3`): one for each listed scalar `κ`
and each `j < N`. -/
noncomputable def candsOf (p L N d0 : ℕ) (kap lT lT' : List FMat) : List (List FVec) :=
  kap.flatMap fun κ => (List.range N).map fun j => candOf p L d0 lT lT' κ j

/-- **The candidates contain the action of every covariant map** (`tensor:T3`, `tensor:g7-field-value-exits`): if the values of `λ_T` and the scalars lie in a subfield `K` of `Mat_L(F_p)`, the
scalars are nonzero, `λ_T` is injective, and the linear bijection `A` of `A₁` satisfies
`λ_{T'} ∘ A = κ (λ_T)^{p^j}` for a listed `κ` and some `j < N`, then the action of `A` on the unit
vectors is a listed candidate. -/
theorem candsOf_spec {p : ℕ} [Fact p.Prime] {L N d0 : ℕ} {kap lT lT' : List FMat}
    (K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))) (hK : IsField K)
    (hTK : ∀ i < d0, decMat (decFp p) L L (lT.getD i []) ∈ K)
    (hkap : ∀ κ ∈ kap, decMat (decFp p) L L κ ∈ K ∧ decMat (decFp p) L L κ ≠ 0)
    (hinj : ∀ v, lamM p L d0 lT v = 0 → v = 0)
    (A : (Fin d0 → ZMod p) →ₗ[ZMod p] (Fin d0 → ZMod p)) (hA : Function.Surjective A)
    (hcov : ∃ κ ∈ kap, ∃ j < N, ∀ v,
      lamM p L d0 lT' (A v) = decMat (decFp p) L L κ * (lamM p L d0 lT v) ^ (p ^ j)) :
    ∃ c ∈ candsOf p L N d0 kap lT lT', ∀ i : Fin d0,
      decVec (decFp p) d0 (c.getD i []) = A (Pi.single i 1) := by
  obtain ⟨κ, hκ, j, hj, hcv⟩ := hcov
  obtain ⟨hκK, hκ0⟩ := hkap κ hκ
  let _ : Field K := hK.toField
  -- the values of `λ_T` lie in `K`
  have hlamK : ∀ v, lamM p L d0 lT v ∈ K := fun v =>
    K.sum_mem fun i _ => K.smul_mem (hTK i i.2) _
  -- `λ_{T'}` is injective
  have hinj' : ∀ u, lamM p L d0 lT' u = 0 → u = 0 := by
    intro u hu
    obtain ⟨v, rfl⟩ := hA u
    rw [hcv] at hu
    have hz : (⟨decMat (decFp p) L L κ, hκK⟩ : K) * (⟨lamM p L d0 lT v, hlamK v⟩ : K) ^ (p ^ j) =
        0 := Subtype.ext (by simpa using hu)
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (congrArg Subtype.val h) hκ0
    · have h0 := congrArg Subtype.val (pow_eq_zero_iff (n := p ^ j)
        (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.1 h)
      have hv : v = 0 := hinj v h0
      rw [hv, map_zero]
  refine ⟨candOf p L d0 lT lT' κ j, List.mem_flatMap.2 ⟨κ, hκ, List.mem_map.2
    ⟨j, List.mem_range.2 hj, rfl⟩⟩, fun i => ?_⟩
  set Y := targ p L κ (lT.getD i []) j with hY
  have hYd : decMat (decFp p) L L Y = decMat (decFp p) L L κ * (lamM p L d0 lT (Pi.single i 1)) ^
      (p ^ j) := by
    rw [hY, targ, decMat_matMulP, decMat_frobL, lamM_single]
  have hw : lamM p L d0 lT' (A (Pi.single i 1)) = decMat (decFp p) L L Y := by
    rw [hcv, hYd]
  have hsol := (sys_iff (p := p) L d0 lT' Y (A (Pi.single i 1))).2 hw
  rcases hs : FpLA.solve p (L * L) d0 (colsM L lT') (flatM L Y) with _ | m
  · exact absurd ⟨_, hsol⟩ ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
  · have hm := (sys_iff (p := p) L d0 lT' Y _).1 (FpLA.solve_some hs).1
    have hc : (candOf p L d0 lT lT' κ j).getD i [] = m := by
      rw [candOf, getD_map_range _ _ i.2, ← hY, hs, Option.getD_some]
    rw [hc]
    have := hinj' (decVec (decFp p) d0 m - A (Pi.single i 1)) (by rw [lamM_sub, hm, hw, sub_self])
    exact sub_eq_zero.1 this

/-! ### Polynomial time -/

theorem colsM_polyTime : ComputableInPolyTime (fun z : ℕ × List FMat => colsM z.1 z.2)
    (encPair encUnary (encList encFMat)) encFMat := by
  have he := GroupIso.Deg2.Alg2.FpA.elt_polyTime
  unfold colsM
  refine mapWithInput (f := fun (z : ℕ × List FMat) (r : ℕ) =>
    z.2.map fun X => [elt X (r / z.1) (r % z.1)]) (by polytime) ?_
  refine mapWithInput (f := fun (q : (ℕ × List FMat) × ℕ) (X : FMat) =>
    [elt X (q.2 / q.1.1) (q.2 % q.1.1)]) (by polytime) ?_
  polytime

theorem flatM_polyTime : ComputableInPolyTime (fun z : ℕ × FMat => flatM z.1 z.2)
    (encPair encUnary encFMat) encFVec := by
  have he := GroupIso.Deg2.Alg2.FpA.elt_polyTime
  unfold flatM
  refine mapWithInput (f := fun (z : ℕ × FMat) (r : ℕ) => [elt z.2 (r / z.1) (r % z.1)])
    (by polytime) ?_
  polytime

theorem targ_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × FMat × FMat × ℕ => targ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat (encPair encFMat encUnary)))) encFMat := by
  have hf := frobL_polyTime
  have hm := GroupIso.Deg2.Alg2.FpA.matMulP_polyTime
  have hf' : ComputableInPolyTime
      (fun z : ℕ × ℕ × FMat × FMat × ℕ => frobL z.1 z.2.1 z.2.2.2.1 z.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encFMat (encPair encFMat encUnary)))) encFMat :=
    hf.comp (g := fun z : ℕ × ℕ × FMat × FMat × ℕ => (z.1, z.2.1, z.2.2.2.1, z.2.2.2.2))
      (by polytime)
  unfold targ
  exact hm.comp (g := fun z : ℕ × ℕ × FMat × FMat × ℕ =>
    (z.1, z.2.1, z.2.2.1, frobL z.1 z.2.1 z.2.2.2.1 z.2.2.2.2)) (by polytime)

/-- The parameters `(p, L, N, d₀, κs, λ_T, λ_{T'})` of the candidates. -/
abbrev encCP : ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    (encPair (encList encFMat) (encPair (encList encFMat) (encList encFMat))))))

theorem candOf_polyTime : ComputableInPolyTime
    (fun z : (ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat) × FMat × ℕ =>
      candOf z.1.1 z.1.2.1 z.1.2.2.2.1 z.1.2.2.2.2.2.1 z.1.2.2.2.2.2.2 z.2.1 z.2.2)
    (encPair encCP (encPair encFMat encUnary)) (encList encFVec) := by
  unfold candOf
  refine mapWithInput (f := fun (z : (ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat) × FMat × ℕ)
    (i : ℕ) => (FpLA.solve z.1.1 (z.1.2.1 * z.1.2.1) z.1.2.2.2.1 (colsM z.1.2.1 z.1.2.2.2.2.2.2)
      (flatM z.1.2.1 (targ z.1.1 z.1.2.1 z.2.1 (z.1.2.2.2.2.2.1.getD i []) z.2.2))).getD [])
    (by polytime) ?_
  let E := encPair (encPair encCP (encPair encFMat encUnary)) encUnary
  have hX : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat) ×
      FMat × ℕ) × ℕ => q.1.1.2.2.2.2.2.1.getD q.2 []) E encFMat := by polytime
  have hT : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat) ×
      FMat × ℕ) × ℕ => targ q.1.1.1 q.1.1.2.1 q.1.2.1 (q.1.1.2.2.2.2.2.1.getD q.2 []) q.1.2.2) E
      encFMat :=
    targ_polyTime.comp (g := fun q : ((ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat) ×
      FMat × ℕ) × ℕ => (q.1.1.1, q.1.1.2.1, q.1.2.1, q.1.1.2.2.2.2.2.1.getD q.2 [], q.1.2.2))
      (by polytime)
  have hF : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat) ×
      FMat × ℕ) × ℕ =>
      flatM q.1.1.2.1 (targ q.1.1.1 q.1.1.2.1 q.1.2.1 (q.1.1.2.2.2.2.2.1.getD q.2 []) q.1.2.2)) E
      encFVec :=
    flatM_polyTime.comp (g := fun q : ((ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat) ×
      FMat × ℕ) × ℕ =>
      (q.1.1.2.1, targ q.1.1.1 q.1.1.2.1 q.1.2.1 (q.1.1.2.2.2.2.2.1.getD q.2 []) q.1.2.2))
      ((by polytime : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ × ℕ × List FMat × List FMat ×
        List FMat) × FMat × ℕ) × ℕ => q.1.1.2.1) E encUnary).prod hT)
  have hC : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat) ×
      FMat × ℕ) × ℕ => colsM q.1.1.2.1 q.1.1.2.2.2.2.2.2) E encFMat :=
    colsM_polyTime.comp (g := fun q : ((ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat) ×
      FMat × ℕ) × ℕ => (q.1.1.2.1, q.1.1.2.2.2.2.2.2)) (by polytime)
  have hS := GroupIso.Deg2.Alg2.FpA.solve_polyTime' (enc := E)
    (p := fun q => q.1.1.1) (n := fun q => q.1.1.2.1 * q.1.1.2.1) (m := fun q => q.1.1.2.2.2.1)
    (by polytime) (by polytime) (by polytime) hC hF
  have e : ∀ o : Option FVec, o.getD [] = o.elim [] fun x => x := fun o => by cases o <;> rfl
  simp only [e]
  exact optionElimWithInput (fallback := fun _ => []) (body := fun _ x => x) hS (const _)
    (by polytime)

/-- **The candidates are computed in polynomial time.** -/
theorem candsOf_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat =>
      candsOf z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)
    encCP (encList (encList encFVec)) := by
  have hc := candOf_polyTime
  unfold candsOf
  refine flatMapWithInput (f := fun (z : ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat)
    (κ : FMat) => (List.range z.2.2.1).map fun j =>
      candOf z.1 z.2.1 z.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2 κ j) (by polytime) ?_
  refine mapWithInput (f := fun (q : (ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat) × FMat)
    (j : ℕ) => candOf q.1.1 q.1.2.1 q.1.2.2.2.1 q.1.2.2.2.2.2.1 q.1.2.2.2.2.2.2 q.2 j)
    (by polytime) ?_
  exact hc.comp (g := fun w : ((ℕ × ℕ × ℕ × ℕ × List FMat × List FMat × List FMat) × FMat) × ℕ =>
    (w.1.1, w.1.2, w.2)) (by polytime)

end GroupIso.W16T3b
