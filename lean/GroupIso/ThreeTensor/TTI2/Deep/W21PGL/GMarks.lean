import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GSys
import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GAlg
import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.Marks

/-!
# The mixed general-linear pattern: every nonzero mark has an admissible mark `(x, φ)`

The marks of the mixed general-linear pattern (`tensor:mixed-general-linear-pattern`: "A mark is `(x, φ)` with
`x ≠ 0`, `φ ∈ Hom_𝔽(A, 𝔽)` and `φ(x) = 1`") in the form of `TTI2/Deep/W21PGL/GMath.lean`: at a
call of Step G7 where exactly two pairs of arguments are paired, for every orientation `i` with
`B_i ≠ 0` and every nonzero mark `ξ` of `V_i` there is an admissible mark `(ξ, u, ψ)` of the shape
of the orientation, and every admissible mark has a projection kernel `U_v` of dimension at most
`2 [𝕂 : F_p]`.

* `exists_admG_l`: the other pair is inserted at `l`: `U_ξ` is an `𝔽`-line (the paper's `𝔽 x`)
  and the hyperplane `ker_𝕂 ψ` with `ψ(u₀) ≠ 0` for some `u₀ ∈ U_ξ` complements it (the paper's
  `ker φ` with `φ(x) = 1`);
* `exists_admG_j`: the other pair is inserted at `j`: `N₀ W_ξ` is an `𝔽`-hyperplane and the line
  `𝕂 u` with `u ∉ N₀ W_ξ` complements it;
* `pairSp_zero`: an unpaired pair has no nonzero invariant pairing;
* `gl_marks_of`, `gl_marks`: the statement at a call.

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL tCall lcC1)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W16Jz (commSub pairSp IrrOn)
open GroupIso.W16Pair (pairB)
open GroupIso.W17Bal (Setting Ten)
open GroupIso.W18Paired (jSl nZ Uof Wof)
open GroupIso.W20PNoFail (KStab finrank_ge_of_stab line_dich setting_tr pos_of_ne jl_con jl_mem
  jj_con jj_mem range_N₀)

/-! ### The abstract existence -/

section Abs

variable {K : Type*} [Field K] {G : Type*} [Group G] {m a b : ℕ} {D : Subgroup G}
  {A : G →* Matrix (Fin a) (Fin a) K} {Jl Jj : Set (Ten K m a b)}
  {N₀ : Matrix (Fin a) (Fin b) K}

theorem kStab_kSpan (u : Fin a → K) : KStab D A (kSpan D A u) := by
  intro c hc w hw
  refine Submodule.span_induction (p := fun w _ => c *ᵥ w ∈ kSpan D A u) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨k, hk, rfl⟩
    rw [Matrix.mulVec_mulVec]
    exact Submodule.subset_span ⟨_, (commSub D A).mul_mem hc hk, rfl⟩
  · rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx

theorem mem_kSpan_self (u : Fin a → K) : u ∈ kSpan D A u :=
  Submodule.subset_span ⟨1, (commSub D A).one_mem, by rw [Matrix.one_mulVec]⟩

theorem finrank_kSpan_le (u : Fin a → K) :
    finrank K (kSpan D A u) ≤ finrank K (commSub D A) := by
  let φ : Matrix (Fin a) (Fin a) K →ₗ[K] (Fin a → K) :=
    { toFun := fun X => X *ᵥ u
      map_add' := fun X Y => Matrix.add_mulVec X Y _
      map_smul' := fun r X => Matrix.smul_mulVec r X _ }
  have hle : kSpan D A u ≤ (Subalgebra.toSubmodule (commSub D A)).map φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  calc finrank K (kSpan D A u) ≤ finrank K ((Subalgebra.toSubmodule (commSub D A)).map φ) :=
        Submodule.finrank_mono hle
    _ ≤ finrank K (Subalgebra.toSubmodule (commSub D A)) := Submodule.finrank_map_le _ _
    _ = finrank K (commSub D A) := Subalgebra.finrank_toSubmodule _

theorem kStab_kerK (ψ : Fin a → K) : KStab D A (kerK D A ψ) := by
  intro c hc w hw k hk
  rw [Matrix.mulVec_mulVec]
  exact hw _ ((commSub D A).mul_mem hk hc)

theorem finrank_kerK (ψ : Fin a → K) :
    a ≤ finrank K (kerK D A ψ) + finrank K (commSub D A) := by
  let L : (Fin a → K) →ₗ[K] (commSub D A) →ₗ[K] K :=
    LinearMap.mk₂ K (fun w c => ψ ⬝ᵥ ((c : Matrix (Fin a) (Fin a) K) *ᵥ w))
      (fun w w' c => by simp [Matrix.mulVec_add, dotProduct_add])
      (fun r w c => by simp [Matrix.mulVec_smul, dotProduct_smul])
      (fun w c c' => by simp [Matrix.add_mulVec, dotProduct_add])
      (fun r w c => by simp [Matrix.smul_mulVec, dotProduct_smul])
  have hker : LinearMap.ker L = kerK D A ψ := by
    ext w
    rw [LinearMap.mem_ker, mem_kerK]
    constructor
    · intro h k hk
      exact LinearMap.congr_fun h ⟨k, hk⟩
    · intro h
      ext c
      exact h c.1 c.2
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  rw [hker, finrank_fin_fun] at h1
  have h2 : finrank K (LinearMap.range L) ≤ finrank K (commSub D A) :=
    (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq (K := K) (V := commSub D A)).le
  omega

/-- Complementary `𝕂`-stable subspaces from a small one meeting the other in zero. -/
theorem compl_of_dich (hA : IrrOn D A) {U X : Submodule K (Fin a → K)} (hU : KStab D A U)
    (hX : KStab D A X) (hUf : finrank K U ≤ finrank K (commSub D A))
    (hXf : a ≤ finrank K X + finrank K (commSub D A)) {w : Fin a → K} (hwU : w ∈ U)
    (hwX : w ∉ X) : U ⊓ X = ⊥ ∧ U ⊔ X = ⊤ := by
  have hd : U ⊓ X = ⊥ := line_dich hA hU hUf hX fun hle => hwX (hle hwU)
  have hU0 : U ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hwU
    exact hwX (hwU ▸ X.zero_mem)
  have hfU := finrank_ge_of_stab hA hU hU0
  refine ⟨hd, Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq U X
  rw [hd, finrank_bot, finrank_fin_fun] at *
  omega

/-- **An admissible mark when the other pair is inserted at `l`** (`tensor:mixed-general-linear-pattern`: a
functional `φ` with `φ(x) = 1`): the `𝔽`-line `U_ξ` and the hyperplane `ker_𝕂 ψ`, `ψ(u₀) ≠ 0`. -/
theorem exists_admG_l (hA : IrrOn D A) (hNs : LinearMap.range N₀.mulVecLin = ⊤) {ξ : Fin m → K}
    (hJj : Wof Jj ξ = ⊤) (hU1 : KStab D A (Uof Jl ξ))
    (hU2 : finrank K (Uof Jl ξ) ≤ finrank K (commSub D A)) (hU3 : Uof Jl ξ ≠ ⊥) :
    ∃ ψ, AdmG true D A Jl Jj N₀ (ξ, 0, ψ) := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU3
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hw0
  have hU : UvG D A Jl (ξ, (0 : Fin a → K), Pi.single r 1) = Uof Jl ξ := by
    have : kSpan D A (0 : Fin a → K) = ⊥ := by
      refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
      rintro _ ⟨k, -, rfl⟩
      rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
    rw [UvG]
    simp only
    rw [this, sup_bot_eq]
  have hX : XvG D A Jj N₀ (ξ, (0 : Fin a → K), Pi.single r 1) = kerK D A (Pi.single r 1) := by
    rw [XvG]
    simp only
    rw [hJj, Submodule.map_top, hNs, top_inf_eq]
  have hwX : w ∉ kerK D A (Pi.single r 1) := fun h => by
    have := h 1 (commSub D A).one_mem
    rw [Matrix.one_mulVec, single_dotProduct, one_mul] at this
    exact hr this
  obtain ⟨hd, hs⟩ := compl_of_dich hA hU1 (kStab_kerK _) hU2 (finrank_kerK _) hw hwX
  refine ⟨Pi.single r 1, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ShO]
  · rw [hU, hX]; exact hd
  · rw [hU, hX]; exact hs
  · rw [hU]; exact hU1
  · rw [hX]; exact kStab_kerK _

/-- **An admissible mark when the other pair is inserted at `j`**: the hyperplane `N₀ W_ξ` and
the line `𝕂 u`, `u ∉ N₀ W_ξ`. -/
theorem exists_admG_j (hA : IrrOn D A) {ξ : Fin m → K} (hJl : Uof Jl ξ = ⊥)
    (hW1 : KStab D A ((Wof Jj ξ).map N₀.mulVecLin))
    (hW2 : a ≤ finrank K ((Wof Jj ξ).map N₀.mulVecLin) + finrank K (commSub D A))
    (hW4 : (Wof Jj ξ).map N₀.mulVecLin ≠ ⊤) :
    ∃ u, AdmG false D A Jl Jj N₀ (ξ, u, 0) := by
  obtain ⟨u, hu⟩ : ∃ u, u ∉ (Wof Jj ξ).map N₀.mulVecLin := by
    by_contra h; push Not at h; exact hW4 (eq_top_iff.2 fun x _ => h x)
  have hU : UvG D A Jl (ξ, u, (0 : Fin a → K)) = kSpan D A u := by
    rw [UvG]
    simp only
    rw [hJl, bot_sup_eq]
  have hX : XvG D A Jj N₀ (ξ, u, (0 : Fin a → K)) = (Wof Jj ξ).map N₀.mulVecLin := by
    have : kerK D A (0 : Fin a → K) = ⊤ := eq_top_iff.2 fun _ _ _ _ => zero_dotProduct _
    rw [XvG]
    simp only
    rw [this, inf_top_eq]
  obtain ⟨hd, hs⟩ := compl_of_dich hA (kStab_kSpan u) hW1 (finrank_kSpan_le u) hW2
    (mem_kSpan_self u) hu
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ShO]
  · rw [hU, hX]; exact hd
  · rw [hU, hX]; exact hs
  · rw [hU]; exact kStab_kSpan u
  · rw [hX]; exact hW1

/-- The projection kernel of a mark has dimension at most `2 [𝕂 : F_p]`. -/
theorem finrank_UvG_le (hU2 : ∀ ζ, finrank K (Uof Jl ζ) ≤ finrank K (commSub D A))
    (v : MG K m a) : finrank K (UvG D A Jl v) ≤ 2 * finrank K (commSub D A) := by
  have := Submodule.finrank_add_le_finrank_add_finrank (Uof Jl v.1) (kSpan D A v.2.1)
  have h1 := hU2 v.1
  have h2 := finrank_kSpan_le (D := D) (A := A) v.2.1
  show finrank K ↥(Uof Jl v.1 ⊔ kSpan D A v.2.1) ≤ _
  omega

end Abs

/-! ### The marks at a call -/

section MCall

variable {R : TRoot} {C : ℕ} {g : CallSt} (hg : TInv R g) (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg g k)
include hg hC hρ hirr

/-- **An unpaired pair has no nonzero invariant pairing**: if `B_k = 0` in the computed basis
(`pairB = false`), every invariant pairing of `V_{othJ k}` and `V_{othL k}` vanishes. -/
theorem pairSp_zero {k : ℕ} (hp : pairB C g.1 k = false) {N : Matrix (Fin (g.1.d (othJ k)))
    (Fin (g.1.d (othL k))) (ZMod g.1.field.p)}
    (hN : N ∈ pairSp (Dh C g ρ) (ρ (othJ k)) (ρ (othL k))) : N = 0 := by
  have h := (GroupIso.W16Jz.span_bB hg hC hρ hirr k (vmat.symm N)).2
    (by rw [LinearEquiv.apply_symm_apply]; exact hN)
  have hnil : GroupIso.W9Deep.bSp C g.1 (othJ k) (othL k) = [] := by
    unfold pairB at hp
    exact List.eq_nil_of_length_eq_zero (by simpa using hp)
  rw [GroupIso.W16Jz.bB, hnil] at h
  have h0 : vmat.symm N = 0 := by
    simpa [spanVecs] using h
  rw [← LinearEquiv.apply_symm_apply vmat N, h0, map_zero]

variable (hD : ∀ k < 3, IrrOn (Dh C g ρ) (ρ k))
include hD

/-- **The marks at a call with exactly two paired pairs**: in an orientation `i` with `B_i ≠ 0`
and the shape `o = pairB (othL i)`, every nonzero `ξ` has an admissible mark `(ξ, η)`, and every
admissible mark has `dim U_v ≤ 2 [𝕂 : F_p]`. -/
theorem gl_marks_of {i : ℕ} (hi : i < 3) (hpi : pairB C g.1 i = true)
    (hGL : pairB C g.1 (othJ i) ≠ pairB C g.1 (othL i)) :
    (∀ ξ : Fin (g.1.d i) → ZMod g.1.field.p, ξ ≠ 0 →
      ∃ η, AdmG (oG C g.1 i) (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (nZ C g i) (ξ, η)) ∧
    (∀ v, AdmG (oG C g.1 i) (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
        (nZ C g i) v →
      finrank (ZMod g.1.field.p) (UvG (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) v) ≤
        2 * finrank (ZMod g.1.field.p) (commSub (Dh C g ρ) (ρ (othJ i)))) := by
  have hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i)) (nZ C g i) :=
    GroupIso.W17Bal.setting_g hg hC hρ hirr hD hpi
  have hset : ∀ k < 3, pairB C g.1 k = true →
      Setting (Dh C g ρ) (ρ (othJ k)) (ρ (othL k)) (nZ C g k) :=
    fun k _ hk => GroupIso.W17Bal.setting_g hg hC hρ hirr hD hk
  obtain ⟨hdj, hdl⟩ := pos_of_ne hS.ne
  have hNi : Function.Injective (nZ C g i).mulVecLin :=
    GroupIso.W16Jz.ker_bot hS.irrB hS.mem hS.ne
  have hNs := range_N₀ hS
  set Jl := jSl C g i (othL i)
  set Jj := jSl C g i (othJ i)
  set f := finrank (ZMod g.1.field.p) (commSub (Dh C g ρ) (ρ (othJ i))) with hfdef
  -- the pairings of `V_j`, `V_i` and of `V_l`, `V_i`
  have hΦ : pairB C g.1 (othL i) = true → ∃ Φ₀ ∈ pairSp (Dh C g ρ) (ρ (othJ i)) (ρ i),
      Φ₀ ≠ 0 := by
    intro hp
    interval_cases i
    · have h2 := hset 2 (by norm_num) hp
      exact ⟨(nZ C g 2)ᵀ, (setting_tr h2).mem, (setting_tr h2).ne⟩
    · have h2 := hset 2 (by norm_num) hp
      exact ⟨nZ C g 2, h2.mem, h2.ne⟩
    · have h1 := hset 1 (by norm_num) hp
      exact ⟨nZ C g 1, h1.mem, h1.ne⟩
  have hΦz : pairB C g.1 (othL i) = false → ∀ Φ ∈ pairSp (Dh C g ρ) (ρ (othJ i)) (ρ i),
      Φ = 0 := by
    intro hp Φ hΦm
    interval_cases i
    · have := pairSp_zero hg hC hρ hirr (k := 2) hp (GroupIso.W16Jz.transpose_mem hΦm)
      exact Matrix.transpose_eq_zero.1 this
    · exact pairSp_zero hg hC hρ hirr (k := 2) hp hΦm
    · exact pairSp_zero hg hC hρ hirr (k := 1) hp hΦm
  have hΨ : pairB C g.1 (othJ i) = true → ∃ Ψ₀ ∈ pairSp (Dh C g ρ) (ρ (othL i)) (ρ i),
      Ψ₀ ≠ 0 := by
    intro hp
    interval_cases i
    · have h1 := hset 1 (by norm_num) hp
      exact ⟨(nZ C g 1)ᵀ, (setting_tr h1).mem, (setting_tr h1).ne⟩
    · have h0 := hset 0 (by norm_num) hp
      exact ⟨(nZ C g 0)ᵀ, (setting_tr h0).mem, (setting_tr h0).ne⟩
    · have h0 := hset 0 (by norm_num) hp
      exact ⟨nZ C g 0, h0.mem, h0.ne⟩
  have hΨz : pairB C g.1 (othJ i) = false → ∀ Ψ ∈ pairSp (Dh C g ρ) (ρ (othL i)) (ρ i),
      Ψ = 0 := by
    intro hp Ψ hΨm
    interval_cases i
    · have := pairSp_zero hg hC hρ hirr (k := 1) hp (GroupIso.W16Jz.transpose_mem hΨm)
      exact Matrix.transpose_eq_zero.1 this
    · have := pairSp_zero hg hC hρ hirr (k := 0) hp (GroupIso.W16Jz.transpose_mem hΨm)
      exact Matrix.transpose_eq_zero.1 this
    · exact pairSp_zero hg hC hρ hirr (k := 0) hp hΨm
  -- the subspaces `U_ζ`
  have hUsub0 : pairB C g.1 (othL i) = false → ∀ ζ, Uof Jl ζ = ⊥ := by
    intro hp ζ
    refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨T, ⟨t, ht, rfl⟩, v, rfl⟩
    obtain ⟨Φ, hΦm, e⟩ := jl_con hg hC hρ hirr hi ht ζ v
    rw [SetLike.mem_coe, Submodule.mem_bot, e, hΦz hp Φ hΦm, Matrix.zero_mulVec]
  have hU2 : ∀ ζ, finrank (ZMod g.1.field.p) (Uof Jl ζ) ≤ f := by
    intro ζ
    cases hp : pairB C g.1 (othL i)
    · rw [hUsub0 hp ζ, finrank_bot]; exact Nat.zero_le _
    obtain ⟨Φ₀, hΦ₀, hΦ0⟩ := hΦ hp
    have SΦ : Setting (Dh C g ρ) (ρ (othJ i)) (ρ i) Φ₀ :=
      ⟨hS.normal, hD _ (GroupIso.W16Jz.othJ_lt' i), hD i hi, hΦ₀, hΦ0⟩
    let φ : Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othJ i))) (ZMod g.1.field.p)
        →ₗ[ZMod g.1.field.p] (Fin (g.1.d (othJ i)) → ZMod g.1.field.p) :=
      { toFun := fun X => X *ᵥ (Φ₀ *ᵥ ζ)
        map_add' := fun X Y => Matrix.add_mulVec X Y _
        map_smul' := fun r X => Matrix.smul_mulVec r X _ }
    have hle : Uof Jl ζ ≤ (Subalgebra.toSubmodule (commSub (Dh C g ρ) (ρ (othJ i)))).map φ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨T, ⟨t, ht, rfl⟩, v, rfl⟩
      obtain ⟨Φ, hΦm, e⟩ := jl_con hg hC hρ hirr hi ht ζ v
      obtain ⟨c, hc, rfl⟩ := GroupIso.W17Bal.exists_scalar SΦ hΦm
      exact ⟨c, hc, by rw [e]; show c *ᵥ (Φ₀ *ᵥ ζ) = _; rw [Matrix.mulVec_mulVec]⟩
    calc finrank (ZMod g.1.field.p) (Uof Jl ζ)
        ≤ finrank (ZMod g.1.field.p)
          ((Subalgebra.toSubmodule (commSub (Dh C g ρ) (ρ (othJ i)))).map φ) :=
          Submodule.finrank_mono hle
      _ ≤ finrank (ZMod g.1.field.p) (Subalgebra.toSubmodule (commSub (Dh C g ρ) (ρ (othJ i)))) :=
          Submodule.finrank_map_le _ _
      _ = f := Subalgebra.finrank_toSubmodule _
  refine ⟨fun ξ hξ => ?_, fun v _ => finrank_UvG_le hU2 v⟩
  cases ho : pairB C g.1 (othL i)
  · -- the other pair is inserted at `j`
    have hpj : pairB C g.1 (othJ i) = true := by
      rw [ho] at hGL; simpa using hGL
    obtain ⟨Ψ₀, hΨ₀, hΨ0⟩ := hΨ hpj
    have SΨ : Setting (Dh C g ρ) (ρ (othL i)) (ρ i) Ψ₀ :=
      ⟨hS.normal, hD _ (GroupIso.W16Jz.othL_lt' i), hD i hi, hΨ₀, hΨ0⟩
    have SN := setting_tr hS
    have hΨi : Function.Injective Ψ₀.mulVec := GroupIso.W16Jz.ker_bot SΨ.irrB SΨ.mem SΨ.ne
    have hWeq : ∀ ζ w, w ∈ Wof Jj ζ ↔ ∀ c' ∈ commSub (Dh C g ρ) (ρ (othL i)),
        dotProduct ((c' * Ψ₀) *ᵥ ζ) w = 0 := by
      intro ζ w
      constructor
      · intro hw c' hc'
        exact jj_mem hg hC hρ hirr hi hdj (GroupIso.W16Jz.mul_mem_pair hΨ₀ hc') ζ hw
      · rintro h T ⟨t, ht, rfl⟩
        funext r
        obtain ⟨Ψ, hΨm, e⟩ := jj_con hg hC hρ hirr hi ht ζ w
        rw [e r]
        obtain ⟨c', hc', ec⟩ := GroupIso.W17Bal.exists_scalar SΨ (hΨm r)
        rw [ec]
        exact h c' hc'
    have hW1 : KStab (Dh C g ρ) (ρ (othJ i)) ((Wof Jj ξ).map (nZ C g i).mulVecLin) := by
      rintro c hc _ ⟨w, hw, rfl⟩
      have hcN := GroupIso.W16Jz.transpose_mem (GroupIso.W16Jz.mul_mem_pair hS.mem hc)
      obtain ⟨s', hs', es⟩ := GroupIso.W17Bal.exists_scalar SN hcN
      have e2 : c * nZ C g i = nZ C g i * s'ᵀ := by
        have := congrArg Matrix.transpose es
        rwa [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose] at this
      refine ⟨s'ᵀ *ᵥ w, (hWeq ξ _).2 fun c' hc' => ?_, ?_⟩
      · rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc]
        exact (hWeq ξ w).1 hw _ ((commSub _ _).mul_mem hs' hc')
      · simp only [Matrix.mulVecLin_apply]
        rw [Matrix.mulVec_mulVec, ← e2, ← Matrix.mulVec_mulVec]
    have hab := GroupIso.W20PNoFail.a_eq_b hS
    have hfl := GroupIso.W20PNoFail.finrank_comm_eq hS
    have hW2 : g.1.d (othJ i) ≤
        finrank (ZMod g.1.field.p) ((Wof Jj ξ).map (nZ C g i).mulVecLin) + f := by
      rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hNi (Wof Jj ξ))]
      let L : (Fin (g.1.d (othL i)) → ZMod g.1.field.p) →ₗ[ZMod g.1.field.p]
          (commSub (Dh C g ρ) (ρ (othL i))) →ₗ[ZMod g.1.field.p] ZMod g.1.field.p :=
        LinearMap.mk₂ (ZMod g.1.field.p)
          (fun w c' => dotProduct (((c' : Matrix _ _ _) * Ψ₀) *ᵥ ξ) w)
          (fun w w' c' => by simp [dotProduct_add])
          (fun r w c' => by simp [dotProduct_smul])
          (fun w c c' => by simp [Matrix.add_mul, Matrix.add_mulVec, add_dotProduct])
          (fun r w c => by simp [Matrix.smul_mul, Matrix.smul_mulVec, smul_dotProduct])
      have hker : LinearMap.ker L = Wof Jj ξ := by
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
    have hW4 : (Wof Jj ξ).map (nZ C g i).mulVecLin ≠ ⊤ := by
      intro htop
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
    obtain ⟨u, hu⟩ := exists_admG_j (hD _ (GroupIso.W16Jz.othJ_lt' i)) (hUsub0 ho ξ) hW1 hW2 hW4
    refine ⟨(u, 0), ?_⟩
    have e : oG C g.1 i = false := ho
    rw [e]
    exact hu
  · -- the other pair is inserted at `l`
    have hpj : pairB C g.1 (othJ i) = false := by
      rw [ho] at hGL; simpa using hGL
    obtain ⟨Φ₀, hΦ₀, hΦ0⟩ := hΦ ho
    have hΦi : Function.Injective Φ₀.mulVec :=
      GroupIso.W16Jz.ker_bot (hD i hi) hΦ₀ hΦ0
    have hJj : Wof Jj ξ = ⊤ := by
      refine eq_top_iff.2 fun w _ => ?_
      rintro T ⟨t, ht, rfl⟩
      funext r
      obtain ⟨Ψ, hΨm, e⟩ := jj_con hg hC hρ hirr hi ht ξ w
      rw [e r, hΨz hpj _ (hΨm r), Matrix.zero_mulVec, zero_dotProduct]
      rfl
    have hUmem : ∀ c ∈ commSub (Dh C g ρ) (ρ (othJ i)), c *ᵥ (Φ₀ *ᵥ ξ) ∈ Uof Jl ξ := by
      intro c hc
      rw [Matrix.mulVec_mulVec]
      exact jl_mem hg hC hρ hirr hi hdl (GroupIso.W16Jz.mul_mem_pair hΦ₀ hc) ξ
    have SΦ : Setting (Dh C g ρ) (ρ (othJ i)) (ρ i) Φ₀ :=
      ⟨hS.normal, hD _ (GroupIso.W16Jz.othJ_lt' i), hD i hi, hΦ₀, hΦ0⟩
    have hU1 : KStab (Dh C g ρ) (ρ (othJ i)) (Uof Jl ξ) := by
      intro c hc u hu
      refine Submodule.span_induction (p := fun u _ => c *ᵥ u ∈ Uof Jl ξ) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨T, ⟨t, ht, rfl⟩, v, rfl⟩
        obtain ⟨Φ, hΦm, e⟩ := jl_con hg hC hρ hirr hi ht ξ v
        obtain ⟨c₁, hc₁, rfl⟩ := GroupIso.W17Bal.exists_scalar SΦ hΦm
        rw [e, ← Matrix.mulVec_mulVec]
        have := hUmem _ ((commSub _ _).mul_mem hc hc₁)
        rwa [← Matrix.mulVec_mulVec] at this
      · rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
      · intro r x _ hx; rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx
    have hU3 : Uof Jl ξ ≠ ⊥ := by
      intro hbot
      have hmem := hUmem 1 (commSub _ _).one_mem
      rw [Matrix.one_mulVec, hbot, Submodule.mem_bot] at hmem
      exact hξ (hΦi (by rw [hmem, Matrix.mulVec_zero]))
    obtain ⟨ψ, hψ⟩ := exists_admG_l (hD _ (GroupIso.W16Jz.othJ_lt' i)) hNs hJj hU1 (hU2 ξ) hU3
    refine ⟨(0, ψ), ?_⟩
    have e : oG C g.1 i = true := ho
    rw [e]
    exact hψ

end MCall

end GroupIso.W21PGL
