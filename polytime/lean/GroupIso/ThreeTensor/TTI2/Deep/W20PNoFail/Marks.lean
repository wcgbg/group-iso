import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.Steps
import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.AdmEx
import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.Slices

/-!
# The self-dual pattern: every nonzero mark has an admissible Lean mark

The marks of `tensor:projected-pairing-contractions` in the self-dual pattern (`tensor:removing-pairing-terms-from-marked-contractions`: "For `x ≠ 0`, choose a nondegenerate `𝔽`-subspace `E ≤ A` of dimension at most two
containing `x`. If `b(x,x) ≠ 0`, use `E = 𝔽 x`. Otherwise choose `y` with `b(x,y) ≠ 0` and use
`E = ⟨x, y⟩_𝔽`") in the Lean form of `W18Paired.Adm`: for every orientation `i` and every nonzero
mark `ξ` of `V_i` there is `η` such that `(ξ, η)` is admissible, and every admissible mark has a
projection kernel `U_v` of dimension at most `2 [𝕂 : F_p]`.

* `sd_marks`: the statement at a call of Step G7 in the self-dual pattern.
-/

namespace GroupIso.W20PNoFail

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL tCall lcC1)
open GroupIso.W12Cubic (Dh)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W16Jz (commSub pairSp)
open GroupIso.W17Bal (Setting)
open GroupIso.W18Paired (Adm Uv jSl nZ Uof Wof)

/-! ### Schur facts in a setting -/

section SetF

variable {K : Type*} [Field K] {G : Type*} [Group G] {a b : ℕ} {D : Subgroup G}
  {A : G →* Matrix (Fin a) (Fin a) K} {B : G →* Matrix (Fin b) (Fin b) K}
  {N₀ : Matrix (Fin a) (Fin b) K}

omit [Group G] in
theorem pos_of_ne {N : Matrix (Fin a) (Fin b) K} (h : N ≠ 0) : 0 < a ∧ 0 < b := by
  refine ⟨Nat.pos_of_ne_zero fun h0 => h ?_, Nat.pos_of_ne_zero fun h0 => h ?_⟩
  · ext r; exact absurd r.2 (by omega)
  · ext _ s; exact absurd s.2 (by omega)

/-- The transposed setting. -/
theorem setting_tr (hS : Setting D A B N₀) : Setting D B A N₀ᵀ :=
  ⟨hS.normal, hS.irrB, hS.irrA, GroupIso.W16Jz.transpose_mem hS.mem, fun h => hS.ne (by
    rw [← Matrix.transpose_transpose N₀, h, Matrix.transpose_zero])⟩

/-- The linear map `X ↦ X N₀` on the commutant. -/
def mulRL (hN : N₀ ∈ pairSp D A B) : (commSub D A) →ₗ[K] pairSp D A B where
  toFun X := ⟨(X : Matrix (Fin a) (Fin a) K) * N₀, GroupIso.W16Jz.mul_mem_pair hN X.2⟩
  map_add' _ _ := Subtype.ext (Matrix.add_mul _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.smul_mul _ _ _)

/-- **The commutants of two paired irreducible modules have the same dimension.** -/
theorem finrank_comm_eq (hS : Setting D A B N₀) :
    Module.finrank K (commSub D B) = Module.finrank K (commSub D A) := by
  have hS' := setting_tr hS
  let e1 := LinearEquiv.ofBijective (mulRL hS.mem)
    (GroupIso.W16Jz.mulRight_bijective hS.irrA hS.irrB hS.mem hS.ne)
  let e2 := LinearEquiv.ofBijective (mulRL hS'.mem)
    (GroupIso.W16Jz.mulRight_bijective hS'.irrA hS'.irrB hS'.mem hS'.ne)
  let e3 : pairSp D B A ≃ₗ[K] pairSp D A B :=
    { toFun := fun N => ⟨(N : Matrix (Fin b) (Fin a) K)ᵀ, GroupIso.W16Jz.transpose_mem N.2⟩
      invFun := fun N => ⟨(N : Matrix (Fin a) (Fin b) K)ᵀ, GroupIso.W16Jz.transpose_mem N.2⟩
      map_add' := fun N N' => Subtype.ext (Matrix.transpose_add _ _)
      map_smul' := fun c N => Subtype.ext (Matrix.transpose_smul _ _)
      left_inv := fun N => Subtype.ext (Matrix.transpose_transpose _)
      right_inv := fun N => Subtype.ext (Matrix.transpose_transpose _) }
  rw [e2.finrank_eq, e3.finrank_eq, ← e1.finrank_eq]

end SetF

/-! ### The marks at a call -/

section MCall

variable {R : TRoot} {C : ℕ} {g : CallSt} (hg : TInv R g) (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg g k)
  (hD : ∀ k < 3, GroupIso.W16Jz.IrrOn (Dh C g ρ) (ρ k))
  (hSa : ∀ k < 3, Setting (Dh C g ρ) (ρ (othJ k)) (ρ (othL k)) (nZ C g k))
include hg hC hρ hirr hD hSa

/-- **The marks at a call with all three pairs paired.** -/
theorem marks_of {i : ℕ} (hi : i < 3) :
    (∀ ξ : Fin (g.1.d i) → ZMod g.1.field.p, ξ ≠ 0 →
      ∃ η, Adm (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
        (ξ, η)) ∧
    (∀ v, Adm (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i) v →
      finrank (ZMod g.1.field.p) (Uv (jSl C g i (othL i)) v) ≤
        2 * finrank (ZMod g.1.field.p) (commSub (Dh C g ρ) (ρ (othJ i)))) := by
  -- the pairings `Φ₀` of `V_j`, `V_i` and `Ψ₀` of `V_l`, `V_i`
  obtain ⟨Φ₀, hΦ₀, hΦ0⟩ : ∃ Φ₀ ∈ pairSp (Dh C g ρ) (ρ (othJ i)) (ρ i), Φ₀ ≠ 0 := by
    interval_cases i
    · exact ⟨(nZ C g 2)ᵀ, (setting_tr (hSa 2 (by norm_num))).mem,
        (setting_tr (hSa 2 (by norm_num))).ne⟩
    · exact ⟨nZ C g 2, (hSa 2 (by norm_num)).mem, (hSa 2 (by norm_num)).ne⟩
    · exact ⟨nZ C g 1, (hSa 1 (by norm_num)).mem, (hSa 1 (by norm_num)).ne⟩
  obtain ⟨Ψ₀, hΨ₀, hΨ0⟩ : ∃ Ψ₀ ∈ pairSp (Dh C g ρ) (ρ (othL i)) (ρ i), Ψ₀ ≠ 0 := by
    interval_cases i
    · exact ⟨(nZ C g 1)ᵀ, (setting_tr (hSa 1 (by norm_num))).mem,
        (setting_tr (hSa 1 (by norm_num))).ne⟩
    · exact ⟨(nZ C g 0)ᵀ, (setting_tr (hSa 0 (by norm_num))).mem,
        (setting_tr (hSa 0 (by norm_num))).ne⟩
    · exact ⟨nZ C g 0, (hSa 0 (by norm_num)).mem, (hSa 0 (by norm_num)).ne⟩
  have hS := hSa i hi
  have SΦ : Setting (Dh C g ρ) (ρ (othJ i)) (ρ i) Φ₀ :=
    ⟨hS.normal, hD _ (GroupIso.W16Jz.othJ_lt' i), hD i hi, hΦ₀, hΦ0⟩
  have SΨ : Setting (Dh C g ρ) (ρ (othL i)) (ρ i) Ψ₀ :=
    ⟨hS.normal, hD _ (GroupIso.W16Jz.othL_lt' i), hD i hi, hΨ₀, hΨ0⟩
  have SN := setting_tr hS
  obtain ⟨hdj, hdl⟩ := pos_of_ne hS.ne
  have hNi : Function.Injective (nZ C g i).mulVecLin :=
    GroupIso.W16Jz.ker_bot hS.irrB hS.mem hS.ne
  have hNs := range_N₀ hS
  have hΦi : Function.Injective Φ₀.mulVec := GroupIso.W16Jz.ker_bot SΦ.irrB SΦ.mem SΦ.ne
  have hΨi : Function.Injective Ψ₀.mulVec := GroupIso.W16Jz.ker_bot SΨ.irrB SΨ.mem SΨ.ne
  have hΦs := GroupIso.W16Jz.range_top SΦ.irrA SΦ.mem SΦ.ne
  have hΨs := GroupIso.W16Jz.range_top SΨ.irrA SΨ.mem SΨ.ne
  set Jl := jSl C g i (othL i)
  set Jj := jSl C g i (othJ i)
  -- `U_ζ = 𝕂 Φ₀ ζ`
  have hUmem : ∀ ζ, ∀ c ∈ commSub (Dh C g ρ) (ρ (othJ i)), c *ᵥ (Φ₀ *ᵥ ζ) ∈ Uof Jl ζ := by
    intro ζ c hc
    rw [Matrix.mulVec_mulVec]
    exact jl_mem hg hC hρ hirr hi hdl (GroupIso.W16Jz.mul_mem_pair hΦ₀ hc) ζ
  have hUsub : ∀ ζ u, u ∈ Uof Jl ζ → ∃ c ∈ commSub (Dh C g ρ) (ρ (othJ i)),
      u = c *ᵥ (Φ₀ *ᵥ ζ) := by
    intro ζ u hu
    refine Submodule.span_induction (p := fun u _ => ∃ c ∈ commSub (Dh C g ρ) (ρ (othJ i)),
      u = c *ᵥ (Φ₀ *ᵥ ζ)) ?_ ⟨0, (commSub _ _).zero_mem, by rw [Matrix.zero_mulVec]⟩ ?_ ?_ hu
    · rintro _ ⟨T, ⟨t, ht, rfl⟩, v, rfl⟩
      obtain ⟨Φ, hΦ, e⟩ := jl_con hg hC hρ hirr hi ht ζ v
      obtain ⟨c, hc, rfl⟩ := GroupIso.W17Bal.exists_scalar SΦ hΦ
      exact ⟨c, hc, by rw [e, ← Matrix.mulVec_mulVec]⟩
    · rintro x y - - ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
      exact ⟨c + c', (commSub _ _).add_mem hc hc', by rw [Matrix.add_mulVec]⟩
    · rintro r x - ⟨c, hc, rfl⟩
      exact ⟨r • c, (commSub _ _).smul_mem hc r, by rw [Matrix.smul_mulVec]⟩
  -- `W_ζ`
  have hWeq : ∀ ζ w, w ∈ Wof Jj ζ ↔ ∀ c' ∈ commSub (Dh C g ρ) (ρ (othL i)),
      dotProduct ((c' * Ψ₀) *ᵥ ζ) w = 0 := by
    intro ζ w
    constructor
    · intro hw c' hc'
      exact jj_mem hg hC hρ hirr hi hdj (GroupIso.W16Jz.mul_mem_pair hΨ₀ hc') ζ hw
    · rintro h T ⟨t, ht, rfl⟩
      funext r
      obtain ⟨Ψ, hΨ, e⟩ := jj_con hg hC hρ hirr hi ht ζ w
      rw [e r]
      obtain ⟨c', hc', ec⟩ := GroupIso.W17Bal.exists_scalar SΨ (hΨ r)
      rw [ec]
      exact h c' hc'
  -- the hypotheses of `exists_adm`
  set f := finrank (ZMod g.1.field.p) (commSub (Dh C g ρ) (ρ (othJ i))) with hfdef
  have hU1 : ∀ ζ, KStab (Dh C g ρ) (ρ (othJ i)) (Uof Jl ζ) := by
    intro ζ c hc u hu
    obtain ⟨c₁, hc₁, rfl⟩ := hUsub ζ u hu
    rw [Matrix.mulVec_mulVec]
    exact hUmem ζ _ ((commSub _ _).mul_mem hc hc₁)
  have hU2 : ∀ ζ, finrank (ZMod g.1.field.p) (Uof Jl ζ) ≤ f := by
    intro ζ
    let φ : Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othJ i))) (ZMod g.1.field.p)
        →ₗ[ZMod g.1.field.p]
        (Fin (g.1.d (othJ i)) → ZMod g.1.field.p) :=
      { toFun := fun X => X *ᵥ (Φ₀ *ᵥ ζ)
        map_add' := fun X Y => Matrix.add_mulVec X Y _
        map_smul' := fun r X => Matrix.smul_mulVec r X _ }
    have hle : Uof Jl ζ ≤ (Subalgebra.toSubmodule (commSub (Dh C g ρ) (ρ (othJ i)))).map φ := by
      intro u hu
      obtain ⟨c, hc, rfl⟩ := hUsub ζ u hu
      exact ⟨c, hc, rfl⟩
    calc finrank (ZMod g.1.field.p) (Uof Jl ζ)
        ≤ finrank (ZMod g.1.field.p)
          ((Subalgebra.toSubmodule (commSub (Dh C g ρ) (ρ (othJ i)))).map φ) :=
          Submodule.finrank_mono hle
      _ ≤ finrank (ZMod g.1.field.p) (Subalgebra.toSubmodule (commSub (Dh C g ρ) (ρ (othJ i)))) :=
          Submodule.finrank_map_le _ _
      _ = f := Subalgebra.finrank_toSubmodule _
  have hU3 : ∀ ξ : Fin (g.1.d i) → ZMod g.1.field.p, ξ ≠ 0 → Uof Jl ξ ≠ ⊥ := by
    intro ξ hξ hbot
    have hmem := hUmem ξ 1 (commSub _ _).one_mem
    rw [Matrix.one_mulVec, hbot, Submodule.mem_bot] at hmem
    exact hξ (hΦi (by rw [hmem, Matrix.mulVec_zero]))
  have hU4 : ∀ X : Submodule (ZMod g.1.field.p) (Fin (g.1.d (othJ i)) → ZMod g.1.field.p),
      X ≠ ⊤ → ∃ η, ¬ Uof Jl η ≤ X := by
    intro X hX
    obtain ⟨w, hw⟩ : ∃ w, w ∉ X := by
      by_contra h; push Not at h; exact hX (eq_top_iff.2 fun x _ => h x)
    obtain ⟨η, hη⟩ : w ∈ LinearMap.range (Matrix.toLin' Φ₀) := by rw [hΦs]; trivial
    refine ⟨η, fun hle => hw ?_⟩
    have := hle (hUmem η 1 (commSub _ _).one_mem)
    rwa [Matrix.one_mulVec, ← Matrix.toLin'_apply, hη] at this
  have hW1 : ∀ ζ, KStab (Dh C g ρ) (ρ (othJ i)) ((Wof Jj ζ).map (nZ C g i).mulVecLin) := by
    rintro ζ c hc _ ⟨w, hw, rfl⟩
    have hcN := GroupIso.W16Jz.transpose_mem (GroupIso.W16Jz.mul_mem_pair hS.mem hc)
    obtain ⟨s', hs', es⟩ := GroupIso.W17Bal.exists_scalar SN hcN
    have e2 : c * nZ C g i = nZ C g i * s'ᵀ := by
      have := congrArg Matrix.transpose es
      rwa [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose] at this
    refine ⟨s'ᵀ *ᵥ w, (hWeq ζ _).2 fun c' hc' => ?_, ?_⟩
    · rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc]
      exact (hWeq ζ w).1 hw _ ((commSub _ _).mul_mem hs' hc')
    · simp only [Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, ← e2, ← Matrix.mulVec_mulVec]
  have hab := a_eq_b hS
  have hfl := finrank_comm_eq hS
  have hW2 : ∀ ζ, g.1.d (othJ i) ≤
      finrank (ZMod g.1.field.p) ((Wof Jj ζ).map (nZ C g i).mulVecLin) + f := by
    intro ζ
    rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hNi (Wof Jj ζ))]
    let L : (Fin (g.1.d (othL i)) → ZMod g.1.field.p) →ₗ[ZMod g.1.field.p]
        (commSub (Dh C g ρ) (ρ (othL i))) →ₗ[ZMod g.1.field.p] ZMod g.1.field.p :=
      LinearMap.mk₂ (ZMod g.1.field.p)
        (fun w c' => dotProduct (((c' : Matrix _ _ _) * Ψ₀) *ᵥ ζ) w)
        (fun w w' c' => by simp [dotProduct_add])
        (fun r w c' => by simp [dotProduct_smul])
        (fun w c c' => by simp [Matrix.add_mul, Matrix.add_mulVec, add_dotProduct])
        (fun r w c => by simp [Matrix.smul_mul, Matrix.smul_mulVec, smul_dotProduct])
    have hker : LinearMap.ker L = Wof Jj ζ := by
      ext w
      rw [LinearMap.mem_ker, hWeq]
      constructor
      · intro h c' hc'
        exact LinearMap.congr_fun h ⟨c', hc'⟩
      · intro h
        ext c'
        exact h c'.1 c'.2
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    rw [hker, finrank_fin_fun] at h1
    have h2 : finrank (ZMod g.1.field.p) (LinearMap.range L) ≤
        finrank (ZMod g.1.field.p) (commSub (Dh C g ρ) (ρ (othL i))) := by
      exact (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq (K := ZMod g.1.field.p)
        (V := commSub (Dh C g ρ) (ρ (othL i)))).le
    omega
  have hW3 : ∀ z : Fin (g.1.d (othJ i)) → ZMod g.1.field.p, z ≠ 0 →
      ∃ η, z ∉ (Wof Jj η).map (nZ C g i).mulVecLin := by
    intro z hz
    obtain ⟨w, rfl⟩ : z ∈ LinearMap.range (nZ C g i).mulVecLin := by rw [hNs]; trivial
    have hw0 : w ≠ 0 := fun h => hz (by rw [h, map_zero])
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hw0
    obtain ⟨η, hη⟩ : Pi.single r 1 ∈ LinearMap.range (Matrix.toLin' Ψ₀) := by rw [hΨs]; trivial
    refine ⟨η, fun ⟨w', hw', e⟩ => hr ?_⟩
    have hww : w' = w := hNi e
    subst hww
    have := (hWeq η w').1 hw' 1 (commSub _ _).one_mem
    rw [Matrix.one_mul, ← Matrix.toLin'_apply, hη, single_dotProduct, one_mul] at this
    exact this
  have hW4 : ∀ ξ : Fin (g.1.d i) → ZMod g.1.field.p, ξ ≠ 0 →
      (Wof Jj ξ).map (nZ C g i).mulVecLin ≠ ⊤ := by
    intro ξ hξ htop
    have hΨξ : Ψ₀ *ᵥ ξ ≠ 0 := fun h => hξ (hΨi (by rw [h, Matrix.mulVec_zero]))
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hΨξ
    have hmem : (nZ C g i).mulVecLin (Pi.single r 1) ∈ (Wof Jj ξ).map (nZ C g i).mulVecLin := by
      rw [htop]; trivial
    obtain ⟨w', hw', e⟩ := hmem
    have hww : w' = Pi.single r 1 := hNi e
    subst hww
    have := (hWeq ξ _).1 hw' 1 (commSub _ _).one_mem
    rw [Matrix.one_mul, dotProduct_single, mul_one] at this
    exact hr this
  refine ⟨fun ξ hξ => exists_adm (hD _ (GroupIso.W16Jz.othJ_lt' i)) hNi hNs hU1 hU2 (hU3 ξ hξ) hU4
    hW1 hW2 hW3 (hW4 ξ hξ), fun v _ => ?_⟩
  have := Submodule.finrank_add_le_finrank_add_finrank (Uof Jl v.1) (Uof Jl v.2)
  have h1 := hU2 v.1
  have h2 := hU2 v.2
  show finrank (ZMod g.1.field.p) ↥(Uof Jl v.1 ⊔ Uof Jl v.2) ≤ 2 * f
  omega

end MCall

/-- **Every nonzero mark has an admissible mark, with a small projection kernel** (`tensor:removing-pairing-terms-from-marked-contractions`, in the self-dual pattern `tensor:pairing-coordinate-formulas`): at a call of Step G7 where all three pairs of
arguments are paired, for every orientation `i`, every nonzero `ξ ∈ V_i^*` has `η` with
`(ξ, η)` admissible (`W18Paired.Adm`), and `dim U_v ≤ 2 [𝕂 : F_p]` for every admissible `v`. -/
theorem sd_marks {R : TRoot} {C : ℕ} (hC : lcC1 ≤ C) {f : CallSt} (hf : G7Hyp R C f)
    (hall : allPB C (tCall C f).1 = true) [Fact (tCall C f).1.field.p.Prime]
    {ρ : (k : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d k))
      (Fin ((tCall C f).1.d k)) (ZMod (tCall C f).1.field.p)}
    (hρ : (tCall C f).1.RepOK (decFp (tCall C f).1.field.p) ρ) {i : ℕ} (hi : i < 3) :
    (∀ ξ : Fin ((tCall C f).1.d i) → ZMod (tCall C f).1.field.p, ξ ≠ 0 →
      ∃ η, Adm (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
        (jSl C (tCall C f) i (othJ i)) (nZ C (tCall C f) i) (ξ, η)) ∧
    (∀ v, Adm (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
        (jSl C (tCall C f) i (othJ i)) (nZ C (tCall C f) i) v →
      finrank (ZMod (tCall C f).1.field.p) (Uv (jSl C (tCall C f) i (othL i)) v) ≤
        2 * finrank (ZMod (tCall C f).1.field.p) (commSub (Dh C (tCall C f) ρ) (ρ (othJ i)))) := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have hirr : ∀ k < 3, IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  have hD := GroupIso.W17Bal.irrOn_g hC hf hρ
  have hpall : ∀ k < 3, GroupIso.W16Pair.pairB C (tCall C f).1 k = true := by
    simp only [allPB, Bool.and_eq_true] at hall
    intro k hk
    interval_cases k
    · exact hall.1.1
    · exact hall.1.2
    · exact hall.2
  exact marks_of hg hC hρ hirr hD
    (fun k hk => GroupIso.W17Bal.setting_g hg hC hρ hirr hD (hpall k hk)) hi

end GroupIso.W20PNoFail
