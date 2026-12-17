import GroupIso.ThreeTensor.TTI2.Deep.W19Paired.CosSpec
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Main
import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Kern
import GroupIso.ThreeTensor.TTI2.Deep.W20PNat.Call

/-!
# The bad-tuple family with at least two pairs

The bad-tuple family of `tensor:affine-reduction` in the self-dual and
mixed general-linear patterns, when the source has a failing triple of admissible marks in some
orientation `i` with `B_i ≠ 0` (`W18Paired.tupM`, `TTI2/Deep/W18Paired/TupAlg.lean`).

* `failP`, `badI`, `badM`: the first listed failing triple of the source, the candidate cosets
  `W19Paired.cosP` for it, and the first orientation with a failing triple;
* `tPassP_zero`: the triple of zero marks passes the test, so a failing triple has a nonzero
  vector, which `H` moves;
* `paired_natSmall`: the progress of the children, `tensor:g7-centralizer-progress` with
  `tensor:field-quotient-alternative`(ii) for the projected operators; proved in
  `TTI2/Deep/W20PNat/` (`W20PNat.natSmall_ofP`, with `W20PNat.derived_comm_tAlgP` and the
  results of `TTI2/Deep/W19NatSmall/`);
* `badI_ok`, `paired_bad`: the bad-tuple family is a correct outcome with the charge of the paper
  (`W14G7P.TupleCharge`), given `paired_natSmall`.
-/

namespace GroupIso.W19Paired

open Matrix Module
open GroupIso.W17Bal (Ten con slcN kAll n0L eta0 Setting needT QPass dim_eq_of_setting)
open GroupIso.W18Paired (MP pv Adm AdmV TPassP tAlgP dmP dTri Tri pairsI triplesP jSl actV tupOK
  tupP tupM inOmM kerB tupOK_iff isProj_prj prj_eq IsProj Uv Xv Wv Uof Wof)
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall zeroC)
open GroupIso.W10Deep (jSpan)
open GroupIso.W11DeepT (TCore CoreOK locOf)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp exitC minDim)
open GroupIso.W14G7P (AltOut encAlt AltOK G7Charge)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Jz (commSub)
open GroupIso.W16Pair (pairB manyB noPairB onePairB)

/-! ### The zero triple passes -/

section Zero

variable {K : Type} [Field K] [Finite K] {G : Type*} [Group G] {m a b : ℕ} {D : Subgroup G}
  {A : G →* Matrix (Fin a) (Fin a) K} {B : G →* Matrix (Fin b) (Fin b) K}
  {N₀ : Matrix (Fin a) (Fin b) K} {Jl Jj : Set (Ten K m a b)}

/-- **The triple of zero marks passes the test**: its projections are the identity and its
projected operators vanish, so its algebra is `𝕂`, a field, with the identity quotient and the
whole space as annihilator. -/
theorem tPassP_zero (hS : Setting D A B N₀) {need : ℕ} (hneed : need ≤ a) (T : Ten K m a b) :
    TPassP D A Jl Jj N₀ need T (fun _ => (0, 0)) := by
  intro hV
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · exfalso; subst h0; exact hS.ne (Matrix.ext fun r _ => r.elim0)
    · exact h0
  have hc0 : ∀ T' : Ten K m a b, con T' (0 : Fin m → K) = 0 := fun T' => by simp [con]
  have hP : pv Jl Jj N₀ ((0, 0) : MP K m) = 1 := by
    have hv := hV 0
    have hU : Uv Jl ((0, 0) : MP K m) = ⊥ := by
      have h0 : Uof Jl (0 : Fin m → K) = ⊥ := by
        refine le_bot_iff.1 (Submodule.span_le.2 ?_)
        rintro _ ⟨T', -, w, rfl⟩
        rw [hc0, Matrix.zero_mulVec]; exact Submodule.zero_mem _
      simp only [Uv, h0, sup_bot_eq]
    have hX : Xv Jj N₀ ((0, 0) : MP K m) = ⊤ := by
      rw [eq_top_iff, ← hv.sup, hU, bot_sup_eq]
    refine prj_eq hv.disj hv.sup fun w => ⟨?_, ?_⟩
    · rw [Matrix.one_mulVec, hX]; trivial
    · rw [Matrix.one_mulVec, sub_self]; exact Submodule.zero_mem _
  have hle : tAlgP D A Jl Jj N₀ T (fun _ => (0, 0)) ≤ commSub D A := by
    refine Algebra.adjoin_le ?_
    rintro M (hM | ⟨k, rfl⟩ | ⟨k, X, hX, rfl⟩)
    · exact hM
    · show pv Jl Jj N₀ ((0, 0) : MP K m) ∈ commSub D A
      rw [hP]; exact (commSub D A).one_mem
    · show pv Jl Jj N₀ ((0, 0) : MP K m) * X * pv Jl Jj N₀ ((0, 0) : MP K m) ∈ commSub D A
      have : X = 0 := GroupIso.W18Paired.op_cancel hS (by rw [hX, Matrix.zero_mul]; exact hc0 T)
      rw [this, Matrix.mul_zero, Matrix.zero_mul]; exact (commSub D A).zero_mem
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have : Nontrivial (commSub D A) := ⟨⟨0, 1, fun h => by
    have h1 := congrArg Subtype.val h
    exact (one_ne_zero (α := Matrix (Fin a) (Fin a) K)) (by simpa using h1.symm)⟩⟩
  let _ : DivisionRing (commSub D A) := DivisionRing.ofIsUnitOrEqZero fun x => by
    by_cases h : x = 0
    · exact Or.inr h
    · exact Or.inl (GroupIso.W16Jz.isUnit_of_mem_comm hS.irrA x h)
  have : Finite (Matrix (Fin a) (Fin a) K) := inferInstanceAs (Finite (Fin a → Fin a → K))
  let _ : Field (commSub D A) := littleWedderburn _
  refine ⟨commSub D A, inferInstance, (Subalgebra.inclusion hle).toRingHom, ?_⟩
  have htop : GroupIso.W14T23.annKer (tAlgP D A Jl Jj N₀ T (fun _ => (0, 0)))
      (Subalgebra.inclusion hle).toRingHom = ⊤ := by
    refine eq_top_iff.2 fun u _ x hx => ?_
    have : x = 0 := Subalgebra.inclusion_injective hle (by rw [map_zero]; exact hx)
    rw [this]
    simp
  rw [htop, finrank_top, finrank_fin_fun]
  exact hneed

end Zero

/-! ### A nonzero mark is moved -/

/-- **A nonzero mark of an irreducible argument of dimension at least `2` is moved**: otherwise its
orthogonal complement in `V_i` would be a proper nonzero invariant subspace. -/
theorem exists_move_dual {g : CallSt} [Fact (pOf g).Prime] {i : ℕ} (hirr : IrredArg g i)
    (hd : 2 ≤ g.1.d i)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {ξ : Fin (g.1.d i) → ZMod (pOf g)} (hξ : ξ ≠ 0) :
    ∃ σ : g.1.H, (ρ i σ)⁻¹ᵀ *ᵥ ξ ≠ ξ := by
  by_contra hc
  push Not at hc
  set W : Submodule (ZMod (pOf g)) (Fin (g.1.d i) → ZMod (pOf g)) :=
    GroupIso.W12T.perp (Submodule.span (ZMod (pOf g)) {ξ})
  have hfix : ∀ σ : g.1.H, (ρ i σ)ᵀ *ᵥ ξ = ξ := by
    intro σ
    have hu : IsUnit (ρ i σ).det := GroupIso.W11DeepT.isUnit_det_rho ρ i σ
    have e : (ρ i σ)ᵀ * (ρ i σ)⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
    calc (ρ i σ)ᵀ *ᵥ ξ = (ρ i σ)ᵀ *ᵥ ((ρ i σ)⁻¹ᵀ *ᵥ ξ) := by rw [hc σ]
      _ = ξ := by rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
  have hinv : ∀ σ : g.1.H, W.map (Matrix.toLin' (ρ i σ)) ≤ W := by
    rintro σ _ ⟨v, hv, rfl⟩ x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hv' := hv ξ (Submodule.mem_span_singleton_self ξ)
    rw [Matrix.toLin'_apply, smul_dotProduct, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hfix σ, hv', smul_zero]
  obtain ⟨j, hj⟩ : ∃ j, ξ j ≠ 0 := by
    by_contra h; push Not at h; exact hξ (funext h)
  obtain ⟨k, hk⟩ : ∃ k : Fin (g.1.d i), k ≠ j := by
    by_cases h0 : (j : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  rcases hirr ρ hρ W hinv with h | h
  · -- `ξ_k e_j - ξ_j e_k` is a nonzero vector of `W`
    set v : Fin (g.1.d i) → ZMod (pOf g) := ξ k • Pi.single j 1 - ξ j • Pi.single k 1
    have hvW : v ∈ W := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      simp only [v, dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul,
        Pi.smul_apply]
      ring
    rw [h, Submodule.mem_bot] at hvW
    have := congrFun hvW k
    simp [v, hk, hj] at this
  · have hm : (Pi.single j (1 : ZMod (pOf g)) : Fin (g.1.d i) → ZMod (pOf g)) ∈ W := by
      rw [h]; trivial
    have := hm ξ (Submodule.mem_span_singleton_self ξ)
    simp [dotProduct_single] at this
    exact hj this

theorem needT_le' (C : ℕ) (I : QTMTInst) (i : ℕ) : needT C I i ≤ I.d (othJ i) := by
  unfold needT
  exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_div_le _ _)

/-! ### The algorithm -/

section Alg

variable (alg2 : EvalQTMTInst → TransOut) (C : ℕ)

/-- **The first listed failing triple** of marks of the argument `i` for the tensor `t`. -/
noncomputable def failP (I : QTMTInst) (i : ℕ) (t : FVec) : Tri :=
  ((triplesP I i).find? fun S => !tupOK C I i t S).getD (([], []), ([], []), ([], []))

/-- **The bad-tuple family for the orientation `i`.** -/
noncomputable def badI (i : ℕ) (g : CallSt) : AltOut :=
  (none, cosP alg2 C g.1 i (failP C g.1 i g.1.x))

/-- **The bad-tuple family**: the first orientation with `B_i ≠ 0` with a failing source triple. -/
noncomputable def badM (g : CallSt) : AltOut :=
  if pairB C g.1 0 && tupP C g.1 0 g.1.x then badI alg2 C 0 g
  else if pairB C g.1 1 && tupP C g.1 1 g.1.x then badI alg2 C 1 g else badI alg2 C 2 g

end Alg

/-- In the orientation chosen by `badM`, the source has a failing triple. -/
theorem badM_eq {alg2 : EvalQTMTInst → TransOut} {C : ℕ} {g : CallSt}
    (ht : tupM C g.1 g.1.x = true) : ∃ i < 3, pairB C g.1 i = true ∧
      tupP C g.1 i g.1.x = true ∧ badM alg2 C g = badI alg2 C i g := by
  unfold tupM at ht
  unfold badM
  by_cases h0 : (pairB C g.1 0 && tupP C g.1 0 g.1.x) = true
  · rw [ite_eq_left h0]
    rw [Bool.and_eq_true] at h0
    exact ⟨0, by norm_num, h0.1, h0.2, rfl⟩
  · rw [ite_eq_right h0]
    by_cases h1 : (pairB C g.1 1 && tupP C g.1 1 g.1.x) = true
    · rw [ite_eq_left h1]
      rw [Bool.and_eq_true] at h1
      exact ⟨1, by norm_num, h1.1, h1.2, rfl⟩
    · rw [ite_eq_right h1]
      simp only [Bool.not_eq_true] at h0 h1
      rw [h0, h1, Bool.false_or, Bool.false_or, Bool.and_eq_true] at ht
      exact ⟨2, by norm_num, ht.1, ht.2, rfl⟩

/-! ### The progress of the children -/

/-- **The stabilizer of a failing triple of admissible marks and of its projected observations has
small new natural constituents on the operator argument** (the mathematical core of
`tensor:g7-centralizer-progress`, statement of `tensor:g7-centralizer-progress`, proof of `tensor:g7-centralizer-progress`, with
`tensor:field-quotient-alternative`(ii), statement of `tensor:field-quotient-alternative`, proof of `tensor:field-quotient-alternative`, for the projected operators of `tensor:projected-pairing-contractions`, as used for the bad-tuple family of `tensor:affine-reduction` in the self-dual and mixed
general-linear patterns, `tensor:affine-reduction`, and charged in `tensor:g7-image-budget`).

There is `C₁` such that for every threshold constant `C ≥ C₁`, every root parameter `R` and every
call `f` on which Step G7 runs, at the comparison `g = W9Deep.tCall C f` with at least two paired
pairs (`manyB`) after the direct tests, under all the hypotheses of `W18Paired.paired_core` and
with a failing source triple (`tupM = true`), for every orientation `i` with `B_i ≠ 0` (paired
arguments `j`, `l`), every representation `ρ` of the call and the setting of `W17Bal.Bridge`
(`D̂ = W12Cubic.Dh`, `N₀` the first listed basis vector of `B_i`, `𝕂 = End_D̂(V_j)`, the insertions
`Jl`, `Jj` of the other pairs, `W18Paired.jSl`): if `S` is a triple of marks `vₖ = (ξₖ, ηₖ)` of
`V_i` that are admissible and whose projected tuple algebra
`B = alg(𝕂, P_v, P_v M(ξ_v) P_v : v ∈ S)` has no field quotient whose annihilator has dimension at
least `f (a - ⌊a/32⌋)` (`¬ W18Paired.TPassP`), `X` lists the operators with `Xₖ N₀ = T_x(ξₖ)`, and
`gs` generates exactly the stabilizer `K` in `H` of the marks and of the projected observations
`P_{vₖ} Xₖ P_{vₖ} N₀` modulo the relations `𝕂 P_{vₖ} N₀` (`W19Paired.FixP`), then for every
`u ∈ H` the restricted comparison `qT g gs u` of the coset `u K` (`(tensor:restricted-call)`) has
only large natural constituents of dimension at most `63/64` of `dim V_j` on the argument `j`
(`W14G7P.NatSmall`).

For the complete stabilizer of the marks and observations, `tensor:g7-centralizer-progress`
supplies a subgroup `H₁` commuting with `B`. The new large natural types on the represented
summand occur among its simple `H₁`-subquotients (`tensor:g7-centralizer-progress`). Failure of the field
test bounds their prime-field dimensions by `f (n - r)`, for `n = a` and `r = ⌊a/32⌋`, by
`tensor:field-quotient-alternative`.

The paper assumes `a ≥ 64` (`tensor:affine-reduction`, `tensor:g7-image-budget`); as for `W18Bal.bad_natSmall`, the bound
`d_j = [𝕂 : F_p] a` with `a > 68` is derived from the large classical component on `V_j`
(`W11Deep.G2Exit`, `W19NatSmall.dj_big`) once `C ≥ W9Deep.lcC1`.

Proof (`W20PNat.natSmall_ofP`, `tensor:g7-centralizer-progress`, `tensor:field-quotient-alternative`), as for
`W18Bal.bad_natSmall`: the failing triple consists of admissible marks; the third derived
subgroup of `K` centralizes the projected tuple algebra `B` (`W20PNat.derived_comm_tAlgP`: `K`
fixes the marks, hence commutes with the projections `P_v`; on `[K, K]` it centralizes `𝕂`, on the
second derived subgroup it fixes `N₀`, and then the shifts `λ_v(h) P_v` of the projected operators
form a homomorphism to an additive group, `tensor:g7-centralizer-progress`); a new large natural constituent
of `V_j` of dimension above `63/64` of `d_j` gives a simple subquotient for this subgroup
(`W19NatSmall.block_simple`), hence a field quotient of `B` with a large annihilator
(`W19NatSmall.qpass_of_simple`), so the triple passes, a contradiction.

All proved; the proof uses no cited axiom beyond those of `thm:group-1` and `thm:large-component`
(`ron90_quotient` enters only through the tuple test `tupM` of the statement). In the mixed
general-linear pattern no mark with a nonzero vector is admissible in the Lean test
(`W18Paired.Adm` asks the projection kernel to be `U_v`, which is zero there while `X_v` is
proper), so `tupM` is false and this statement is used only in the self-dual pattern. -/
theorem paired_natSmall : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
    zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
    exitIB C (tCall C f).1 = false → manyB C (tCall C f).1 = true →
    inOmM C (tCall C f).1 (tCall C f).1.x = false →
    inOmM C (tCall C f).1 (tCall C f).1.y = false →
    tupM C (tCall C f).1 (tCall C f).1.x = tupM C (tCall C f).1 (tCall C f).1.y →
    kerB C (tCall C f).1 0 = false → kerB C (tCall C f).1 1 = false →
    kerB C (tCall C f).1 2 = false →
    tupM C (tCall C f).1 (tCall C f).1.x = true →
    ∀ i < 3, pairB C (tCall C f).1 i = true →
    ∀ (_ : Fact (tCall C f).1.field.p.Prime)
      (ρ : (i : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d i))
        (Fin ((tCall C f).1.d i)) (ZMod (tCall C f).1.field.p)),
      (tCall C f).1.RepOK (decFp (tCall C f).1.field.p) ρ →
    ∀ S : Fin 3 → MP (ZMod (tCall C f).1.field.p) ((tCall C f).1.d i),
      ¬ TPassP (Dh C (tCall C f) ρ) (ρ (othJ i)) (jSl C (tCall C f) i (othL i))
        (jSl C (tCall C f) i (othJ i))
        (vmat (decVec (decFp (tCall C f).1.field.p)
          ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)))
        (needT C (tCall C f).1 i)
        (slcN (tCall C f).1.d i (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D
          (tCall C f).1.x)) S →
    ∀ X : Fin 3 → Matrix (Fin ((tCall C f).1.d (othJ i))) (Fin ((tCall C f).1.d (othJ i)))
        (ZMod (tCall C f).1.field.p),
      (∀ k, X k * vmat (decVec (decFp (tCall C f).1.field.p)
          ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)) =
        con (slcN (tCall C f).1.d i (decVec (decFp (tCall C f).1.field.p) (tCall C f).1.D
          (tCall C f).1.x)) (S k).1) →
    ∀ gs : List (List ℕ), PermsOK (tCall C f).1.m gs →
      (∀ σ, σ ∈ genGroup (tCall C f).1.m gs ↔ σ ∈ (tCall C f).1.H ∧
        ∃ h : (tCall C f).1.H, h.1 = σ ∧
          FixP (Dh C (tCall C f) ρ) (ρ i) (ρ (othJ i)) (ρ (othL i))
            (jSl C (tCall C f) i (othL i)) (jSl C (tCall C f) i (othJ i))
            (vmat (decVec (decFp (tCall C f).1.field.p)
              ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i))) h S
            (fun k => pv (jSl C (tCall C f) i (othL i)) (jSl C (tCall C f) i (othJ i))
                (vmat (decVec (decFp (tCall C f).1.field.p)
                  ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)))
                (S k) * X k *
              pv (jSl C (tCall C f) i (othL i)) (jSl C (tCall C f) i (othJ i))
                (vmat (decVec (decFp (tCall C f).1.field.p)
                  ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)))
                (S k) *
              vmat (decVec (decFp (tCall C f).1.field.p)
                ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)))) →
    ∀ (u : List ℕ) (σ : Equiv.Perm (Fin (tCall C f).1.m)), PermRep (tCall C f).1.m u σ →
      σ ∈ (tCall C f).1.H →
      GroupIso.W14G7P.NatSmall C (tCall C f) (GroupIso.W11DeepT.qT (tCall C f) gs u) (othJ i) := by
  refine ⟨lcC1, fun C hC R f hf _ _ _ _ _ _ _ _ _ _ _ i hi hpB _ ρ hρ S hTP X hX gs hgs hgen u σ
    hu hσ => ?_⟩
  obtain ⟨a, hda, ha68, hdD⟩ :=
    GroupIso.W19NatSmall.dj_big hC hf hρ (GroupIso.W16Jz.othJ_lt' i)
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have hirr : ∀ k < 3, IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  exact GroupIso.W20PNat.natSmall_ofP hC hg hf.init hirr hρ
    (GroupIso.W17Bal.setting_g hg hC hρ hirr (GroupIso.W17Bal.irrOn_g hC hf hρ) hpB)
    (GroupIso.W18Paired.jSl_inv hg hC hρ hi hirr _ (GroupIso.W16Jz.othL_lt' i))
    (GroupIso.W18Paired.jSl_inv hg hC hρ hi hirr _ (GroupIso.W16Jz.othJ_lt' i))
    hda ha68 hdD hTP hX hgs hgen hu hσ

end GroupIso.W19Paired
