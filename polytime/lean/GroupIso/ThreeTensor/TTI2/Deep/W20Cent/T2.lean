import GroupIso.ThreeTensor.TTI2.Deep.W20Cent.T2Alg
import GroupIso.ThreeTensor.TTI2.Deep.T.T0Full

/-!
# A failing triple of Step T2 bounds the simple constituents of the stabilizer

`tensor:field-quotient-alternative`(ii) (`tensor:field-quotient-alternative`, statement of `tensor:field-quotient-alternative`, proof of `tensor:field-quotient-alternative`)
for the test of Step T2 (`tensor:T2`), with the step of `tensor:g7-centralizer-progress`
(`tensor:g7-centralizer-progress`, proof of `tensor:g7-centralizer-progress`) producing the subgroup that centralizes the algebra: on an
input `g` of the tensor reductions on which Step T0 found the same type (with the recorded pairing
`N`, `W14T23.pairN`), let `K_h` fix the contractions `C_v(T)` of a triple `S` that fails the test.
Then every simple subquotient `U/L` of `A₂`'s dual `V₂` (the module `1` of the call) for elements of
the third derived subgroup of `K_h` has `64 dim(U/L) ≤ 63 dim V₂`.

Proof. The third derived subgroup of `K_h` centralizes the tuple algebra `⟨𝔽^T, M_k⟩` on `V₂`
(`W19NatSmall.derived_comm_tAlg` in the setting `W17Bal.Setting` of `D̂`, `V₂`, `V₃` and `N`),
which contains the transposes of `𝓑_S` (`algB_transpose`). The dual subquotient `L^⊥/U^⊥` of
`A₂ = V₂^*` is simple for the transposed elements, which commute with `𝓑_S` (`dual_simple`). If
`64 dim(U/L) > 63 dim V₂`, then `2 dim(U/L) > dim A₂` and `dim(U/L) ≥ f (a - ⌊a/32⌋)`, where
`dim A₂ = f a` with `a > 68` (`dims_tIn`, as `W19NatSmall.dj_big`), and
`W19NatSmall.qpass_of_simple` makes `S` pass the test, a contradiction.

* `irrOn_tIn`: the arguments of an input of the tensor reductions are irreducible under `D̂`;
* `dims_tIn`: `dim V_k = [End_D(V_k) : F_p] a` with `a > 68`, and `dim V_k ≤ d₀`;
* `finrank_endD`: `[𝔽 : F_p] = [End_D(V₂) : F_p]`;
* `t2_small`: the bound.

Not a numbered environment; all proved.
-/

namespace GroupIso.W20Cent

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf origDim genGroup_le)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (lcC1)
open GroupIso.W12Cubic (Dh)
open GroupIso.W16Jz (IrrOn pairSp commSub)
open GroupIso.W14T23 (endD actA2 algB Passes pairN dT fDeg aDim rDef)
open GroupIso.W19NatSmall (Inv der3)

variable {R : TRoot} {C : ℕ} {g : CallSt}

/-- **The arguments of an input of the tensor reductions are irreducible under `D̂`**
(`W13Cover.arg_D` with the exit of Step G2 and the multiplicity one of Step G5, as in
`W14T23.irredD_of_tIn`). -/
theorem irrOn_tIn (hT : GroupIso.W12Glue.TIn R C g) (hC : lcC1 ≤ C) [Fact g.1.field.p.Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hρ : g.1.RepOK (decFp g.1.field.p) ρ) : ∀ k < 3, IrrOn (Dh C g ρ) (ρ k) := by
  intro k hk
  have hmult : ∀ sg w, GroupIso.W6Deep.locK g.1 k = some (sg, w) → w.length < 2 := by
    intro sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hT.exit k hk
    exact hT.np k hk ⟨sg, w, hloc, hcls, hbig, by omega⟩
  obtain ⟨hD, -⟩ := GroupIso.W13Cover.arg_D hT.tinv hk (hT.irr k hk) (hT.prim k hk) hC hT.init
    (hT.exit k hk) hmult hρ
  exact GroupIso.W16Jz.irrOn_of hD

/-- **`dim V_k = [𝕂 : F_p] a` with `a > 68`, and `dim V_k ≤ d₀`** on an input of the tensor
reductions, for `𝕂 = End_D̂(V_k)` (the argument of `W19NatSmall.dj_big`: the large classical
component of `V_k` consists of matrices commuting with `𝕂`, of which there are at most `p^{d_k a}`,
while it has more than `p^{C d₀} ≥ p^{68 d_k}` elements). -/
theorem dims_tIn (hT : GroupIso.W12Glue.TIn R C g) (hC : lcC1 ≤ C) [Fact g.1.field.p.Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {k : ℕ} (hk : k < 3) :
    ∃ a, g.1.d k = finrank (ZMod g.1.field.p) (commSub (Dh C g ρ) (ρ k)) * a ∧ 68 < a ∧
      g.1.d k ≤ origDim g := by
  classical
  have hp2 : 2 ≤ g.1.field.p := (Fact.out : g.1.field.p.Prime).two_le
  have hmult : ∀ sg w, GroupIso.W6Deep.locK g.1 k = some (sg, w) → w.length < 2 := by
    intro sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hT.exit k hk
    exact hT.np k hk ⟨sg, w, hloc, hcls, hbig, by omega⟩
  have hD := irrOn_tIn hT hC hρ
  set E := commSub (Dh C g ρ) (ρ k) with hE
  have hEu : ∀ X : E, IsUnit X ∨ X = 0 := fun X => by
    by_cases hX : X = 0
    · exact Or.inr hX
    · exact Or.inl (GroupIso.W16Jz.isUnit_of_mem_comm (hD k hk) X hX)
  have hcardE : Nat.card E = g.1.field.p ^ finrank (ZMod g.1.field.p) E := by
    have : Finite (Matrix (Fin (g.1.d k)) (Fin (g.1.d k)) (ZMod g.1.field.p)) :=
      inferInstanceAs (Finite (Fin _ → Fin _ → _))
    have := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod g.1.field.p), ZMod.card]
  obtain ⟨a, hpa, hcomm⟩ := GroupIso.W18Unbal.card_comm_le E hEu
  rw [ZMod.card, hcardE, ← pow_mul] at hpa
  have hda : g.1.d k = finrank (ZMod g.1.field.p) E * a := Nat.pow_right_injective hp2 hpa
  rw [ZMod.card] at hcomm
  obtain ⟨hbig, hdD, hcont⟩ := GroupIso.W18Unbal.cont_D hT.tinv hk (hT.irr k hk) (hT.prim k hk) hC
    hT.init (hT.exit k hk) hmult hρ
  let lin : GroupIso.W13Cover.locS g k →
      ((Fin (g.1.d k) → ZMod g.1.field.p) →ₗ[ZMod g.1.field.p]
        (Fin (g.1.d k) → ZMod g.1.field.p)) :=
    fun q => q.1.val
  let φ : GroupIso.W13Cover.locS g k →
      {M : Matrix (Fin (g.1.d k)) (Fin (g.1.d k)) (ZMod g.1.field.p) // ∀ X ∈ E, M * X = X * M} :=
    fun q => ⟨LinearMap.toMatrix' (lin q), by
      obtain ⟨h, hDh, hq⟩ := hcont q q.2
      have e : lin q = Matrix.toLin' (ρ k h) := by
        rw [← GroupIso.W5Deep.rhoU_apply]; exact congrArg Units.val hq.symm
      rw [e, LinearMap.toMatrix'_toLin']
      intro X hX
      exact hX h ((GroupIso.W12Cubic.mem_Dh).2 hDh)⟩
  have hφ : Function.Injective φ := by
    intro q q' hqq
    have e := LinearMap.toMatrix'.injective (congrArg Subtype.val hqq)
    exact Subtype.ext (Units.ext e)
  have hfin : Finite {M : Matrix (Fin (g.1.d k)) (Fin (g.1.d k)) (ZMod g.1.field.p) //
      ∀ X ∈ E, M * X = X * M} := Subtype.finite
  have hlt : g.1.field.p ^ (68 * g.1.d k) < g.1.field.p ^ (g.1.d k * a) := by
    calc g.1.field.p ^ (68 * g.1.d k)
        ≤ g.1.field.p ^ (C * origDim g) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (le_trans GroupIso.W9Deep.le_lcC1 hC) hdD)
      _ < Nat.card (GroupIso.W13Cover.locS g k) := hbig
      _ ≤ _ := Nat.card_le_card_of_injective φ hφ
      _ ≤ _ := hcomm
  have h68 : 68 * g.1.d k < g.1.d k * a := (Nat.pow_lt_pow_iff_right (by omega)).1 hlt
  refine ⟨a, hda, ?_, hdD⟩
  rw [Nat.mul_comm] at h68
  exact Nat.lt_of_mul_lt_mul_left h68

/-- **`[𝔽 : F_p] = [End_D(V₂) : F_p]`**: transposition maps `𝔽 = End_D(A₂)` onto
`End_D(V₂)`. -/
theorem finrank_endD [Fact (pOf g).Prime]
    (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))) :
    fDeg g ρ C = finrank (ZMod (pOf g)) (commSub (Dh C g ρ) (ρ 1)) := by
  classical
  set E := endD g ρ C
  set F := commSub (Dh C g ρ) (ρ 1)
  have hback : ∀ Y ∈ F, Yᵀ ∈ E := by
    intro Y hY
    refine (Subalgebra.mem_centralizer_iff _).2 ?_
    rintro _ ⟨δ, hδ, rfl⟩
    have hδ' : δ⁻¹ ∈ Dh C g ρ := Subgroup.inv_mem _ hδ
    have hc := hY δ⁻¹ hδ'
    have hinv : (ρ 1 δ)⁻¹ = ρ 1 δ⁻¹ :=
      Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])
    rw [actA2, hinv]
    have := congrArg Matrix.transpose hc
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at this
    exact this.symm
  let e : E ≃ₗ[ZMod (pOf g)] F :=
    { toFun := fun X => ⟨(X : Matrix _ _ _)ᵀ, endD_transpose g ρ X.2⟩
      invFun := fun Y => ⟨(Y : Matrix _ _ _)ᵀ, hback Y Y.2⟩
      map_add' := fun X Y => Subtype.ext (Matrix.transpose_add _ _)
      map_smul' := fun c X => Subtype.ext (Matrix.transpose_smul _ _)
      left_inv := fun X => Subtype.ext (Matrix.transpose_transpose _)
      right_inv := fun Y => Subtype.ext (Matrix.transpose_transpose _) }
  exact e.finrank_eq

/-- **A failing triple of Step T2 bounds the simple constituents of the third derived subgroup of
its stabilizer** (`tensor:field-quotient-alternative`(ii), `tensor:what-matching-contraction-operators-forces`, with
`tensor:g7-centralizer-progress`, for the test of Step T2, `tensor:T2`): on an input `g`
of the tensor reductions on which Step T0 found the same type, if every element of `K_h` fixes the
contractions `C_{S_i}(T)` of a triple `S` failing the test of Step T2, then every simple
subquotient `U/L` of `V₂` (the module `1`) for a family of actions of elements of `K_h^{(3)}` has
`64 dim(U/L) ≤ 63 dim V₂`. -/
theorem t2_small (hT : GroupIso.W12Glue.TIn R C g) (hC : lcC1 ≤ C) [Fact (pOf g).Prime]
    (hst : GroupIso.W13T.sameType C g.1 ≠ none)
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g)}
    (hnp : ¬ Passes g ρ C (pairN C g) (dT g) S) {Kh : Subgroup g.1.H}
    (hfix : ∀ h ∈ Kh, ∀ i, GroupIso.W11DeepT.actC ρ h (GroupIso.W11DeepT.contr g.1.d (S i) (dT g)) =
      GroupIso.W11DeepT.contr g.1.d (S i) (dT g))
    {Sg : Set ((Fin (g.1.d 1) → ZMod (pOf g)) →ₗ[ZMod (pOf g)] (Fin (g.1.d 1) → ZMod (pOf g)))}
    (hSg : ∀ σ ∈ Sg, ∃ h ∈ der3 Kh, ∀ v, σ v = ρ 1 h *ᵥ v)
    {L U : Submodule (ZMod (pOf g)) (Fin (g.1.d 1) → ZMod (pOf g))} (hL : Inv Sg L) (hU : Inv Sg U)
    (hLU : L ≤ U) (hsimple : ∀ M, Inv Sg M → L ≤ M → M ≤ U → M = L ∨ M = U) :
    64 * (finrank (ZMod (pOf g)) U - finrank (ZMod (pOf g)) L) ≤ 63 * g.1.d 1 := by
  classical
  have hf := hT.tinv
  -- the recorded pairing
  obtain ⟨η, hη⟩ := Option.ne_none_iff_exists'.1 hst
  obtain ⟨hd12, hrk, hinvN⟩ := GroupIso.W13T.sameType_some hf hC hρ hT.irr hη
  have hpN : pairN C g =
      GroupIso.W13T.matOf (decVec (decFp g.1.field.p) (g.1.d 1 * g.1.d 2) η) := by
    simp only [pairN, hη, Option.getD_some]
  set N := pairN C g with hN
  rw [← hpN] at hrk hinvN
  have hpos1 := hT.pos 1 (by norm_num)
  have hirr := irrOn_tIn hT hC hρ
  -- the setting of `D̂`, `V₂`, `V₃` and `N`
  have hS : GroupIso.W17Bal.Setting (Dh C g ρ) (ρ 1) (ρ 2) N := by
    have hn := GroupIso.W18Nu.Dh_normal hf hC hρ
    refine ⟨fun h δ hδ => ?_, hirr 1 (by norm_num), hirr 2 (by norm_num), hinvN, fun h0 => ?_⟩
    · have := hn.conj_mem δ hδ h⁻¹
      rwa [inv_inv] at this
    · rw [h0, Matrix.rank_zero] at hrk
      omega
  -- the third derived subgroup of `K_h` centralizes the tuple algebra
  have hfix' : ∀ h ∈ Kh, ∀ k, ρ 1 h * GroupIso.W17Bal.con (tenS g (dT g) S) (unitS g k) *
      (ρ 2 h)ᵀ - GroupIso.W17Bal.con (tenS g (dT g) S) (unitS g k) ∈
        pairSp (Dh C g ρ) (ρ 1) (ρ 2) := by
    intro h hh k
    rw [con_tenS]
    have := hfix h hh k
    unfold GroupIso.W11DeepT.actC at this
    rw [this, sub_self]
    exact Submodule.zero_mem _
  have hcomm0 := GroupIso.W19NatSmall.derived_comm_tAlg hS hfix'
  -- the numerical facts
  obtain ⟨a, hda, ha68, -⟩ := dims_tIn hT hC hρ (by norm_num : (1 : ℕ) < 3)
  have hfD := finrank_endD (C := C) ρ
  set f := finrank (ZMod g.1.field.p) (commSub (Dh C g ρ) (ρ 1)) with hfdef
  have hfpos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0, zero_mul] at hda; omega
    · exact h0
  have haD : aDim g ρ C = a := by
    show g.1.d 1 / fDeg g ρ C = a
    rw [hfD, hda, Nat.mul_div_cancel_left _ hfpos]
  have hneed : fDeg g ρ C * (aDim g ρ C - rDef g ρ C) = f * (a - a / 32) := by
    rw [rDef, haD, hfD]
  have hn1 : 64 * (f * (a - a / 32)) ≤ 63 * g.1.d 1 := by
    rw [hda]
    have key : 64 * (a - a / 32) ≤ 63 * a := by omega
    calc 64 * (f * (a - a / 32)) = f * (64 * (a - a / 32)) := by ring
      _ ≤ f * (63 * a) := Nat.mul_le_mul_left _ key
      _ = 63 * (f * a) := by ring
  by_contra hlt
  push Not at hlt
  -- the dual subquotient of `A₂`
  obtain ⟨hU', hL', hLU', hsimple', hdim'⟩ := dual_simple hL hU hLU hsimple
  have hcomm : ∀ τ ∈ tr '' Sg, ∀ Y ∈ algB g ρ C N (dT g) S, ∀ v, τ (Y *ᵥ v) = Y *ᵥ τ v := by
    rintro _ ⟨σ, hσ, rfl⟩ Y hY v
    obtain ⟨h, hh, hσv⟩ := hSg σ hσ
    have hσm : LinearMap.toMatrix' σ = ρ 1 h := by
      have : σ = Matrix.toLin' (ρ 1 h) := LinearMap.ext fun v => by
        rw [hσv, Matrix.toLin'_apply]
      rw [this, LinearMap.toMatrix'_toLin']
    have hYt := algB_transpose g ρ hd12 hrk (dT g) S hY
    have hc := hcomm0 h hh _ hYt
    have hc' : Y * (ρ 1 h)ᵀ = (ρ 1 h)ᵀ * Y := by
      have := congrArg Matrix.transpose hc
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at this
    simp only [tr, hσm, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hc']
  apply hnp
  have hq := GroupIso.W19NatSmall.qpass_of_simple hU' hL' hLU' hsimple' (by omega)
    (algB g ρ C N (dT g) S) hcomm (need := fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) (by omega)
  exact hq

open GroupIso.MatrixGroup in
open GroupIso.W5Deep (matK flagA) in
open GroupIso.W6Deep (jK) in
open GroupIso.W11DeepT (qT) in
open GroupIso.W19NatSmall (sigD conjSet inv_map simple_map cast_mulVec der3_map_of_eq der3_mono
  map_der3 qT_rep_entry' block_simple) in
/-- **A large classical block of a restricted comparison gives a simple constituent for the third
derived subgroup of the group of the cosets** (`tensor:g7-centralizer-progress`; the first half of
`W19NatSmall.natSmall_of`): for the restricted comparison `q = qT g gs u` in a coset of `K = ⟨gs⟩`
and a block `s` of the flag of `V_k(q)` whose local component is classical with
`|S_s/Z(S_s)| > p^{C d₀}`, there are a family `Σ` of actions on `V_k(g)` of elements of the third
derived subgroup of `K` and a simple `Σ`-invariant subquotient `U/L` of dimension `dim X_s`. -/
theorem child_simple (hC : lcC1 ≤ C) (hg : TInv R g) {gs : List (List ℕ)}
    (hgs : PermsOK g.1.m gs) (hgsH : ∀ l ∈ gs, ∀ τ, PermRep g.1.m l τ → τ ∈ g.1.H)
    (hlen : gs.length ≤ R.L * R.L) {u : List ℕ} {σ : Equiv.Perm (Fin g.1.m)}
    (hu : PermRep g.1.m u σ) (hσ : σ ∈ g.1.H) (hq : TInv R (qT g gs u)) [Fact g.1.field.p.Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {k : ℕ} (hk : k < 3)
    (hdD : g.1.d k ≤ origDim (qT g gs u))
    {s : ℕ} (hs : s < FlagOut.t (flagA (matK (qT g gs u).1 k))) {sg : List FMat}
    {w : List (List FVec)}
    (hsw : (GroupIso.W9Deep.lcAlg C (jK (qT g gs u).1 k)).1.getD s none = some (sg, w))
    (hcl : IsClassicalLocal (matK (qT g gs u).1 k).H (flagA (matK (qT g gs u).1 k))
      (GroupIso.W9Deep.lcAlg C (jK (qT g gs u).1 k)).1 s)
    (hbig : pOf (qT g gs u) ^ (C * origDim (qT g gs u)) <
      centralQuotCard
        (localS (matK (qT g gs u).1 k).H (flagA (matK (qT g gs u).1 k))
          (GroupIso.W9Deep.lcAlg C (jK (qT g gs u).1 k)).1 s)
        (blockKer (matK (qT g gs u).1 k).H
          (FlagOut.L (matK (qT g gs u).1 k).p (matK (qT g gs u).1 k).d
            (flagA (matK (qT g gs u).1 k)) s)
          (FlagOut.U (matK (qT g gs u).1 k).p (matK (qT g gs u).1 k).d
            (flagA (matK (qT g gs u).1 k)) s))) :
    ∃ (Sg : Set ((Fin (g.1.d k) → ZMod g.1.field.p) →ₗ[ZMod g.1.field.p]
        (Fin (g.1.d k) → ZMod g.1.field.p)))
      (L U : Submodule (ZMod g.1.field.p) (Fin (g.1.d k) → ZMod g.1.field.p)),
      (∀ τ ∈ Sg, ∃ h ∈ der3 ((genGroup g.1.m gs).comap g.1.H.subtype), ∀ v, τ v = ρ k h *ᵥ v) ∧
      Inv Sg L ∧ Inv Sg U ∧ L ≤ U ∧ (∀ M, Inv Sg M → L ≤ M → M ≤ U → M = L ∨ M = U) ∧
      finrank (ZMod g.1.field.p) U = finrank (ZMod g.1.field.p) L + coordN w := by
  classical
  have hpq : Fact (qT g gs u).1.field.p.Prime := ⟨hg.ok.1.1⟩
  have hqd : (qT g gs u).1.d k = g.1.d k := GroupIso.W11DeepT.qT_d u hk
  obtain ⟨ρc, hρc⟩ := hq.ok.1.2.2.rep
  have hentry := qT_rep_entry' hg hgs hgsH hlen hu hσ hρ hρc hk
  have hHq : (matK (qT g gs u).1 k).H =
      (⊤ : Subgroup (qT g gs u).1.H).map (GroupIso.W5Deep.rhoU ρc k) :=
    Subgroup.ext fun x => by
      have hx := GroupIso.W5Deep.mem_matK_iff hρc hq.ok.1.2.2.reps_len
        hq.ok.1.2.2.perms (GroupIso.W5Deep.k_lt_dims hq hk) x
      constructor
      · intro hm
        obtain ⟨h, hh⟩ := hx.1 hm
        exact ⟨h, trivial, hh⟩
      · intro hm
        obtain ⟨h, -, hh⟩ := hm
        exact hx.2 ⟨h, hh⟩
  have hJ : (jK (qT g gs u).1 k).Valid := GroupIso.W6Deep.jK_valid hq hk
  have hspec := GroupIso.W10Deep.lcAlg_spec hC (jK (qT g gs u).1 k) hJ
  have hloc := hspec.item1 s hs
  have hFS : FlagOut.Spec (matK (qT g gs u).1 k).p (matK (qT g gs u).1 k).d
      (flagA (matK (qT g gs u).1 k)) (matK (qT g gs u).1 k).H := hJ.2
  have hpm : Fact (matK (qT g gs u).1 k).p.Prime := ⟨hg.ok.1.1⟩
  have hdims : FlagOut.dim (matK (qT g gs u).1 k).p (matK (qT g gs u).1 k).d
      (flagA (matK (qT g gs u).1 k)) s ≤ g.1.d k := by
    have h1 := Submodule.finrank_le (FlagOut.U (matK (qT g gs u).1 k).p
      (matK (qT g gs u).1 k).d (flagA (matK (qT g gs u).1 k)) s)
    rw [Module.finrank_fin_fun] at h1
    have h2 : (matK (qT g gs u).1 k).d = g.1.d k := hqd
    unfold FlagOut.dim
    omega
  have hbig68 : (matK (qT g gs u).1 k).p ^ (68 * FlagOut.dim (matK (qT g gs u).1 k).p
      (matK (qT g gs u).1 k).d (flagA (matK (qT g gs u).1 k)) s) <
      centralQuotCard (localS (matK (qT g gs u).1 k).H (flagA (matK (qT g gs u).1 k))
        (GroupIso.W9Deep.lcAlg C (jK (qT g gs u).1 k)).1 s)
        (blockKer (matK (qT g gs u).1 k).H
          (FlagOut.L (matK (qT g gs u).1 k).p (matK (qT g gs u).1 k).d
            (flagA (matK (qT g gs u).1 k)) s)
          (FlagOut.U (matK (qT g gs u).1 k).p (matK (qT g gs u).1 k).d
            (flagA (matK (qT g gs u).1 k)) s)) := by
    refine lt_of_le_of_lt (Nat.pow_le_pow_right hg.ok.1.1.pos ?_) hbig
    calc 68 * FlagOut.dim (matK (qT g gs u).1 k).p (matK (qT g gs u).1 k).d
          (flagA (matK (qT g gs u).1 k)) s ≤ 68 * g.1.d k := Nat.mul_le_mul_left _ hdims
      _ ≤ C * origDim (qT g gs u) := Nat.mul_le_mul (le_trans GroupIso.W9Deep.le_lcC1 hC) hdD
  let Sgq : Set ((Fin ((qT g gs u).1.d k) → ZMod g.1.field.p) →ₗ[ZMod g.1.field.p]
      (Fin ((qT g gs u).1.d k) → ZMod g.1.field.p)) :=
    sigD (matK (qT g gs u).1 k).H (localS (matK (qT g gs u).1 k).H
      (flagA (matK (qT g gs u).1 k)) (GroupIso.W9Deep.lcAlg C (jK (qT g gs u).1 k)).1 s)
  obtain ⟨L', U', hL', hU', hLU', hsimple, hdim⟩ : ∃ L' U' : Submodule (ZMod g.1.field.p)
      (Fin ((qT g gs u).1.d k) → ZMod g.1.field.p), Inv Sgq L' ∧ Inv Sgq U' ∧ L' ≤ U' ∧
      (∀ M, Inv Sgq M → L' ≤ M → M ≤ U' → M = L' ∨ M = U') ∧
      finrank (ZMod g.1.field.p) U' = finrank (ZMod g.1.field.p) L' + coordN w :=
    block_simple hFS hs hsw hloc hcl hbig68
  let cE : (Fin ((qT g gs u).1.d k) → ZMod g.1.field.p) ≃ₗ[ZMod g.1.field.p]
      (Fin (g.1.d k) → ZMod g.1.field.p) :=
    LinearEquiv.funCongrLeft _ _ (finCongr hqd.symm)
  let Kh : Subgroup g.1.H := (genGroup g.1.m gs).comap g.1.H.subtype
  let ι : (qT g gs u).1.H →* g.1.H :=
    { toFun := fun h => ⟨h.1, genGroup_le hgsH h.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hιK : (⊤ : Subgroup (qT g gs u).1.H).map ι ≤ Kh := by
    rintro _ ⟨h, -, rfl⟩
    exact h.2
  have hfam : ∀ σ' ∈ Sgq, ∃ h : (qT g gs u).1.H, ι h ∈ der3 Kh ∧
      ∀ y, σ' y = ρc k h *ᵥ y := by
    intro σ' hσ'
    obtain ⟨x, ⟨hxD, -⟩, rfl⟩ := hσ'
    obtain ⟨h, hh, hx⟩ := der3_map_of_eq (GroupIso.W5Deep.rhoU ρc k) hHq hxD
    refine ⟨h, ?_, fun y => ?_⟩
    · have : ι h ∈ (der3 (⊤ : Subgroup (qT g gs u).1.H)).map ι := ⟨h, hh, rfl⟩
      rw [map_der3] at this
      exact der3_mono hιK this
    · subst hx
      exact congrArg (fun F => F y) (GroupIso.W5Deep.rhoU_apply ρc k h)
  refine ⟨conjSet cE Sgq, L'.map (cE : (Fin ((qT g gs u).1.d k) → ZMod g.1.field.p) →ₗ[ZMod
      g.1.field.p] (Fin (g.1.d k) → ZMod g.1.field.p)), U'.map (cE : (Fin ((qT g gs u).1.d k) →
      ZMod g.1.field.p) →ₗ[ZMod g.1.field.p] (Fin (g.1.d k) → ZMod g.1.field.p)), ?_, inv_map hL',
    inv_map hU', Submodule.map_mono hLU', simple_map hsimple, ?_⟩
  · rintro τ ⟨σ', hσ', rfl⟩
    obtain ⟨h, hιh, hσy⟩ := hfam σ' hσ'
    refine ⟨ι h, hιh, fun y => ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hσy]
    exact cast_mulVec hqd _ _ (fun a b => hentry h a b) y
  · rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
    exact hdim

open GroupIso.W11DeepT (qT) in
/-- **Small simple constituents of the group of the cosets give `W14G7P.NatSmall`**: if every simple
subquotient of `V_k(g)` for a family of actions of elements of the third derived subgroup of
`K = ⟨gs⟩` has dimension at most `63/64 dim V_k(g)`, then every large natural constituent of the
argument `k` of the restricted comparison `qT g gs u` is small compared with `V_k(g)`
(`child_simple`). -/
theorem natSmall_of_bound (hC : lcC1 ≤ C) (hg : TInv R g) {gs : List (List ℕ)}
    (hgs : PermsOK g.1.m gs) (hgsH : ∀ l ∈ gs, ∀ τ, PermRep g.1.m l τ → τ ∈ g.1.H)
    (hlen : gs.length ≤ R.L * R.L) {u : List ℕ} {σ : Equiv.Perm (Fin g.1.m)}
    (hu : PermRep g.1.m u σ) (hσ : σ ∈ g.1.H) (hq : TInv R (qT g gs u)) [Fact g.1.field.p.Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hρ : g.1.RepOK (decFp g.1.field.p) ρ) {k : ℕ} (hk : k < 3)
    (hdD : g.1.d k ≤ origDim (qT g gs u))
    (hB : ∀ (Sg : Set ((Fin (g.1.d k) → ZMod g.1.field.p) →ₗ[ZMod g.1.field.p]
        (Fin (g.1.d k) → ZMod g.1.field.p)))
      (L U : Submodule (ZMod g.1.field.p) (Fin (g.1.d k) → ZMod g.1.field.p)),
      (∀ τ ∈ Sg, ∃ h ∈ der3 ((genGroup g.1.m gs).comap g.1.H.subtype), ∀ v, τ v = ρ k h *ᵥ v) →
      Inv Sg L → Inv Sg U → L ≤ U → (∀ M, Inv Sg M → L ≤ M → M ≤ U → M = L ∨ M = U) →
      64 * (finrank (ZMod g.1.field.p) U - finrank (ZMod g.1.field.p) L) ≤ 63 * g.1.d k) :
    GroupIso.W14G7P.NatSmall C g (qT g gs u) k := by
  intro s hs sg w hsw hcl hbig
  obtain ⟨Sg, L, U, hSg, hL, hU, hLU, hsimple, hdim⟩ :=
    child_simple hC hg hgs hgsH hlen hu hσ hq hρ hk hdD hs hsw hcl hbig
  have := hB Sg L U hSg hL hU hLU hsimple
  rw [hdim, Nat.add_sub_cancel_left] at this
  exact this

/-- The fixing property of `W14T23.TupleCharge` for the elements of `⟨gs⟩` in `H`. -/
theorem fix_comap [Fact (pOf g).Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    {gs : List (List ℕ)} {S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g)}
    (hK : ∀ σ ∈ genGroup g.1.m gs, ∃ h : g.1.H, h.1 = σ ∧
      ∀ i, GroupIso.W11DeepT.actA ρ h (S i) = S i ∧
        GroupIso.W11DeepT.actC ρ h (GroupIso.W11DeepT.contr g.1.d (S i) (dT g)) =
          GroupIso.W11DeepT.contr g.1.d (S i) (dT g)) :
    ∀ h ∈ (genGroup g.1.m gs).comap g.1.H.subtype, ∀ i,
      GroupIso.W11DeepT.actC ρ h (GroupIso.W11DeepT.contr g.1.d (S i) (dT g)) =
        GroupIso.W11DeepT.contr g.1.d (S i) (dT g) := by
  intro h hh i
  obtain ⟨h', he, hh'⟩ := hK h.1 hh
  rw [show h' = h from Subtype.ext he] at hh'
  exact (hh' i).2

open GroupIso.W11DeepT (qT CoverOK) in
open GroupIso.W13T (rotC rotI rotRep repOK_rotRep) in
/-- **The restricted comparisons of a same-type tuple choice of Step T2 have small natural
constituents** (`tensor:g7-image-budget`, for Step T2:
`tensor:field-quotient-alternative`(ii), `tensor:what-matching-contraction-operators-forces`, with `tensor:g7-centralizer-progress`): on an input `g` of the tensor reductions whose permuted call `permC g` is an input
on which Step T0 found the same type, if the outcome `o` (correct at `g`, with the cosets
`CoverOK`) is a same-type tuple choice (`W14T23.TupleCharge` at `permC g`), then for the argument
`k` of `g` that is `A₂` of the permuted call, every restricted comparison `qT g gs u`, `u ∈ us`,
has only large natural constituents of dimension at most `63/64 dim V_k(g)` on `V_k`
(`W14G7P.NatSmall`). -/
theorem natSmall_t2 (hC : lcC1 ≤ C) (hT : GroupIso.W12Glue.TIn R C g)
    (hT'' : GroupIso.W12Glue.TIn R C (GroupIso.W14T23.permC g))
    (hst : GroupIso.W13T.sameType C (GroupIso.W14T23.permC g).1 ≠ none)
    {o : GroupIso.W11DeepT.TCore}
    (htc : GroupIso.W14T23.TupleCharge R C (GroupIso.W14T23.permC g) o)
    (hcov : CoverOK R g o.2.1 o.2.2) {u : List ℕ} (hu : u ∈ o.2.1) (hq : TInv R (qT g o.2.2 u))
    (horig : origDim (qT g o.2.2 u) = origDim g) :
    ∃ k < 3, GroupIso.W14G7P.NatSmall C g (qT g o.2.2 u) k := by
  classical
  have hp : Fact g.1.field.p.Prime := ⟨hT.tinv.ok.1.1⟩
  obtain ⟨ρ, hρ⟩ := hT.tinv.ok.1.2.2.rep
  have h3 : 3 ≤ g.1.dims.length := GroupIso.W13T.dims3_of_tinv hT.tinv
  obtain ⟨σ, hσu, hσ⟩ := hcov.reps u hu
  by_cases h0 : g.1.d 0 ≤ g.1.d 1 ∧ g.1.d 0 ≤ g.1.d 2
  · -- the call itself: `A₂ = V_1^*`
    have e : GroupIso.W14T23.permC g = g := ite_eq_left h0
    rw [e] at hT'' hst htc
    obtain ⟨S, hS⟩ := htc.tuple
    obtain ⟨hnp, hK⟩ := hS ρ hρ
    obtain ⟨_, -, -, hdD⟩ := dims_tIn hT hC hρ (by norm_num : (1 : ℕ) < 3)
    refine ⟨1, by norm_num, natSmall_of_bound hC hT.tinv hcov.perms hcov.gsH hcov.len hσu hσ hq hρ
      (by norm_num) (by rw [horig]; exact hdD) fun Sg L U hSg hL hU hLU hsimple => ?_⟩
    exact t2_small hT'' hC hst hρ hnp (fix_comap hK) hSg hL hU hLU hsimple
  by_cases h1 : g.1.d 1 ≤ g.1.d 2
  · -- the call rotated once: `A₂ = V_2^*`
    have e : GroupIso.W14T23.permC g = rotC g := (ite_eq_right h0).trans (ite_eq_left h1)
    rw [e] at hT'' hst htc
    have : Fact (pOf (rotC g)).Prime := hp
    have hρ'' : (rotC g).1.RepOK (decFp (pOf g)) (rotRep g.1 ρ) :=
      repOK_rotRep g.1 (decFp (pOf g)) h3 hρ
    obtain ⟨S, hS⟩ := htc.tuple
    obtain ⟨hnp, hK⟩ := hS (rotRep g.1 ρ) hρ''
    obtain ⟨_, -, -, hdD⟩ := dims_tIn hT hC hρ (by norm_num : (2 : ℕ) < 3)
    refine ⟨2, by norm_num, natSmall_of_bound hC hT.tinv hcov.perms hcov.gsH hcov.len hσu hσ hq hρ
      (by norm_num) (by rw [horig]; exact hdD) fun Sg L U hSg hL hU hLU hsimple => ?_⟩
    exact t2_small hT'' hC hst hρ'' hnp (fix_comap hK) hSg hL hU hLU hsimple
  · -- the call rotated twice: `A₂ = V_0^*`
    have e : GroupIso.W14T23.permC g = rotC (rotC g) := (ite_eq_right h0).trans (ite_eq_right h1)
    rw [e] at hT'' hst htc
    have : Fact (pOf (rotC (rotC g))).Prime := hp
    have h3' : 3 ≤ (rotI g.1).dims.length := by
      rw [GroupIso.W13T.rotI_dims_length g.1 h3]; exact h3
    have hρ'' : (rotC (rotC g)).1.RepOK (decFp (pOf g)) (rotRep (rotI g.1) (rotRep g.1 ρ)) :=
      repOK_rotRep (rotI g.1) (decFp (pOf g)) h3' (repOK_rotRep g.1 (decFp (pOf g)) h3 hρ)
    obtain ⟨S, hS⟩ := htc.tuple
    obtain ⟨hnp, hK⟩ := hS (rotRep (rotI g.1) (rotRep g.1 ρ)) hρ''
    obtain ⟨_, -, -, hdD⟩ := dims_tIn hT hC hρ (by norm_num : (0 : ℕ) < 3)
    refine ⟨0, by norm_num, natSmall_of_bound hC hT.tinv hcov.perms hcov.gsH hcov.len hσu hσ hq hρ
      (by norm_num) (by rw [horig]; exact hdD) fun Sg L U hSg hL hU hLU hsimple => ?_⟩
    exact t2_small hT'' hC hst hρ'' hnp (fix_comap hK) hSg hL hU hLU hsimple

end GroupIso.W20Cent
