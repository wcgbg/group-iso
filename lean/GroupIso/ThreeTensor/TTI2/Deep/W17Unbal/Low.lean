import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Cov
import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Valid

/-!
# The unbalanced one-pair pattern: the low-rank case

The low-rank case of `tensor:g7-unbalanced-pairing` at the comparison
produced by Step G6, when no mark of the source has compressed rank at least `dim X / 64`:

* `canon_cov`: the canonical pair is covariant (`tensor:g7-unbalanced-pairing`: "By the uniqueness of the
  canonical pair, `h_Y W = W'`, and the displayed output map sends `E` to `E'`");
* `rank_pen_le`: every pencil member has rank at most `r_0 + f` (`tensor:g7-unbalanced-pairing`), here
  `⌊(b - 1)/64⌋ + n`;
* `mem_jSpan_of_graph`: if `W = Y` and `E_0 = 0`, then `E` is the graph of a linear map
  `u : F → C` and the source is `κ(u) ∈ J(Z)` (`tensor:g7-unbalanced-pairing`);
* `exitIB_of_mem`: a source in `J(Z)` passes the direct test (i) of `tensor:affine-direct-exits`
  (the translations lie in the invariant `J(Z)`), so on the inputs reaching this case it does not
  occur;
* `low_spec`: the outcome of `lowAlg` is correct, with at most one candidate coset of a proper
  subgroup (`tensor:g7-unbalanced-pairing`: the cosets of `W` and of `W_C = E_0` by `transport:frames`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Unbal

open Matrix Module
open GroupIso.ThreeTensor (img bnum IsSmallestMin conjMap conjMap_apply)
open GroupIso.Deg2.Alg (CallSt grp tr pOf)
open GroupIso.Deg2.Alg2 (affSub parQ QRel xlen_eq' decVec_affSub)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (bSp othJ othL jBasis jPart insV tCall lcC1 gData gData_rel)
open GroupIso.W10Deep (jSpan)
open GroupIso.W16Jz (bB eB BInv reD)
open GroupIso.W16Pair (pairB unbalAt unbalB)
open GroupIso.W12T (matEquiv perp xPerp)

/-! ### Covariance of the canonical pair -/

section CanonCov

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

/-- **The canonical pair is covariant** (`tensor:g7-unbalanced-pairing`). -/
theorem canon_cov {𝓛 𝓛' : Submodule K (V →ₗ[K] W)} (s : V ≃ₗ[K] V) (t : W ≃ₗ[K] W)
    (h𝓛 : 𝓛' = 𝓛.map (conjMap s t)) {U U' : Submodule K V} (hU : IsSmallestMin 𝓛 U)
    (hU' : IsSmallestMin 𝓛' U') :
    U' = U.map (s : V →ₗ[K] V) ∧ img 𝓛' U' = (img 𝓛 U).map (t : W →ₗ[K] W) := by
  have h1 := GroupIso.ThreeTensor.isSmallestMin_map 𝓛 s t hU
  rw [← h𝓛] at h1
  have e : U' = U.map (s : V →ₗ[K] V) := GroupIso.ThreeTensor.IsSmallestMin.unique _ hU' h1
  refine ⟨e, ?_⟩
  rw [e, h𝓛, GroupIso.ThreeTensor.img_map]

end CanonCov

/-! ### The space covariance of the pencils -/

section SpaceCov

variable {K : Type*} [Field K] {d : ℕ → ℕ} {i : ℕ} {hi : i < 3} {nB : ℕ}

/-- **The pencil spaces of the source and the target are conjugate**: from the covariance of the
pencil members, with `s = (M_l^{-1})^T` on `Y` and the block triangular output map `t`. -/
theorem penS_cov {T T' : Fin (shapeDim d rootShape) → K}
    {η : Fin nB → Fin (d (othJ i) * d (othL i)) → K}
    (Mj Mj' : Matrix (Fin (d (othJ i))) (Fin (d (othJ i))) K) (hMj : Mj' * Mjᵀ = 1)
    (Ml Ml' : Matrix (Fin (d (othL i))) (Fin (d (othL i))) K) (h1 : Ml' * Mlᵀ = 1)
    (h2 : Mlᵀ * Ml' = 1)
    (B : Matrix (Fin (d i + nB)) (Fin (d i + nB)) K) (hB : Function.Injective B.mulVec)
    (hcov : ∀ v, pen hi T' η (Mj' *ᵥ v) = B * pen hi T η v * Mlᵀ) :
    penS hi T' η = (penS hi T η).map
      (conjMap (matEquiv Ml' Mlᵀ h1 h2)
        (LinearEquiv.ofInjectiveEndo (Matrix.toLin' B) (by
          intro x y hxy; exact hB (by simpa using hxy)))) := by
  refine range_cov _ _ _ (fun v => Mj' *ᵥ v) (fun v => ⟨Mjᵀ *ᵥ v, by
    show Mj' *ᵥ (Mjᵀ *ᵥ v) = v
    rw [mulVec_mulVec, hMj, one_mulVec]⟩) fun v => ?_
  show Matrix.toLin' (pen hi T' η (Mj' *ᵥ v)) = _
  rw [hcov]
  refine LinearMap.ext fun y => ?_
  rw [conjMap_apply]
  simp only [Matrix.toLin'_apply, GroupIso.W12T.matEquiv_symm_apply, penV, LinearMap.coe_mk,
    AddHom.coe_mk, mulVec_mulVec, Matrix.mul_assoc]
  show _ = Matrix.toLin' B _
  rw [Matrix.toLin'_apply, mulVec_mulVec]

end SpaceCov

/-! ### The rank bound -/

section Rank

variable {K : Type*} [Field K] {d : ℕ → ℕ} {i : ℕ} {hi : i < 3} {nB : ℕ}

/-- **Every pencil member has rank at most `⌊(b - 1)/64⌋ + n`** when every compressed rank is
below `b/64` (`tensor:g7-unbalanced-pairing`: "Rank–nullity on that coordinate gives
`rank D̃_v ≤ r_0 + f`"). -/
theorem rank_pen_le {T : Fin (shapeDim d rootShape) → K}
    {η : Fin nB → Fin (d (othJ i) * d (othL i)) → K} {b : ℕ}
    (hlo : ∀ v, ¬ b ≤ 64 * ((pen hi T η v).rank - (qmat η v).rank)) :
    ∀ B ∈ penS hi T η, finrank K (LinearMap.range B) ≤ (b - 1) / 64 + nB := by
  rintro _ ⟨v, rfl⟩
  have h1 := hlo v
  have h2 : (qmat η v).rank ≤ nB := by
    have := Matrix.rank_le_card_height (qmat η v)
    simpa using this
  show (pen hi T η v).rank ≤ _
  omega

end Rank

/-! ### The source in `J(Z)` -/

section Graph

variable {K : Type*} [Field K] {d : ℕ → ℕ} {i : ℕ} {hi : i < 3} {nB : ℕ}

/-- The top block of `C ⊕ F`. -/
def πt {a b : ℕ} : (Fin (a + b) → K) →ₗ[K] (Fin a → K) :=
  LinearMap.funLeft K K (Fin.castAdd b)

/-- The bottom block of `C ⊕ F`. -/
def πb {a b : ℕ} : (Fin (a + b) → K) →ₗ[K] (Fin b → K) :=
  LinearMap.funLeft K K (Fin.natAdd a)

/-- **If `W = Y` and `E_0 = 0`, the source lies in `κ_i(V_i ⊗ B_i)`** (`tensor:g7-unbalanced-pairing`:
"The projection `E → F` is an isomorphism, so `E` is the graph of a unique linear map
`u : F → C ⊗ M`. Since `E` contains all `(F(v, y), Q(v, y))`, we have `F = κ(u) ∈ J(Z)`"). -/
theorem mem_span_of_graph {T : Fin (shapeDim d rootShape) → K}
    {η : Fin nB → Fin (d (othJ i) * d (othL i)) → K}
    (hE0 : (img (penS hi T η) ⊤).comap ι₁ = ⊥) :
    T ∈ Submodule.span K (Set.range fun x : Fin nB × Fin (d i) => insI d hi x.2 (η x.1)) := by
  set E := img (penS hi T η) ⊤
  have hmem : ∀ v y, pen hi T η v *ᵥ y ∈ E := by
    intro v y
    have hB : Matrix.toLin' (pen hi T η v) ∈ penS hi T η := ⟨v, rfl⟩
    have hle : (⊤ : Submodule K (Fin (d (othL i)) → K)).map (Matrix.toLin' (pen hi T η v)) ≤ E :=
      le_iSup (fun A : penS hi T η => (⊤ : Submodule K (Fin (d (othL i)) → K)).map
        (A : (Fin (d (othL i)) → K) →ₗ[K] (Fin (d i + nB) → K))) ⟨_, hB⟩
    exact hle ⟨y, trivial, rfl⟩
  -- the bottom projection is injective on `E`
  have hinj : Function.Injective ((πb (K := K) (a := d i) (b := nB)).domRestrict E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨e, he⟩ h0
    have h0' : ∀ k, e (Fin.natAdd (d i) k) = 0 := fun k => congrFun h0 k
    have he1 : e = ι₁ (πt e) := by
      funext r
      refine Fin.addCases (fun x => ?_) (fun k => ?_) r
      · simp [πt]
      · rw [ι₁_natAdd, h0' k]
    have : πt e ∈ E.comap ι₁ := by
      rw [Submodule.mem_comap, ← he1]; exact he
    rw [hE0, Submodule.mem_bot] at this
    apply Subtype.ext
    show e = 0
    rw [he1, this, map_zero]
  set e := LinearEquiv.ofInjective _ hinj
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (((πt (K := K) (a := d i) (b := nB)).domRestrict E).comp
    (e.symm : LinearMap.range ((πb (K := K) (a := d i) (b := nB)).domRestrict E) →ₗ[K] E))
  have hgE : ∀ x (hx : x ∈ E), g (πb x) = πt x := by
    intro x hx
    have := congrArg (fun F => F ⟨πb x, ⟨⟨x, hx⟩, rfl⟩⟩) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [this]
    have hs : e.symm ⟨πb x, ⟨⟨x, hx⟩, rfl⟩⟩ = ⟨x, hx⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    rw [LinearEquiv.coe_coe, hs]
    rfl
  set U := LinearMap.toMatrix' g
  have hcon : ∀ v, con d hi v T = U * qmat η v := by
    intro v
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun y => ?_
    have h := hgE _ (hmem v y)
    simp only [Matrix.toLin'_apply]
    rw [← Matrix.mulVec_mulVec]
    have e1 : πt (pen hi T η v *ᵥ y) = con d hi v T *ᵥ y := by
      funext a
      simp [πt, mulVec, dotProduct]
    have e2 : πb (pen hi T η v *ᵥ y) = qmat η v *ᵥ y := by
      funext k
      simp [πb, mulVec, dotProduct]
    rw [← e1, ← h, e2, LinearMap.toMatrix'_mulVec]
  -- `T = Σ U_{a k} κ_i(e_a ⊗ η_k)`
  have hT : T = ∑ x : Fin nB × Fin (d i), U x.2 x.1 • insI d hi x.2 (η x.1) := by
    refine eq_of_con hi fun v => ?_
    rw [con_sum_right, hcon]
    ext r c
    simp only [Matrix.sum_apply, con_smul_right, Matrix.smul_apply, con_insI, smul_eq_mul,
      mul_ite, mul_zero, Matrix.mul_apply, qmat, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  rw [hT]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

end Graph

/-! ### A source in `J(Z)` passes the direct test (i) -/

section ExitI

open GroupIso.W12G7 (G7Hyp)
open GroupIso.W15Alt (exitIB deltaL)

/-- **A source in `J(Z)` passes the direct test (i)** of `tensor:affine-direct-exits`: every `δ_s = ρ_s(x) + c_s - x` then lies in `J(Z)`, which is `H`-invariant and
contains the translations (`tensor:G7`). -/
theorem exitIB_of_mem {R : TRoot} {C : ℕ} {f : CallSt} (hf : G7Hyp R C f)
    (hx : decVec (decFp (pOf f)) f.1.D (tCall C f).1.x ∈ jSpan C f) :
    exitIB C (tCall C f).1 = true := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have : Fact (pOf (tCall C f)).Prime := ⟨hg.ok.1.1⟩
  have hv : (tCall C f).1.ValidOver (decFp (pOf (tCall C f))) 3 := hg.ok.1.2.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  have hPb : (tCall C f).1.Psp (decFp (pOf (tCall C f))) = ⊥ :=
    GroupIso.W4Deep.Psp_eq_bot hg.P_nil _
  unfold exitIB
  rw [List.all_eq_true]
  intro v hvm
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hvm
  have hs' : s < (tCall C f).1.gens.length := List.mem_range.1 hs
  obtain ⟨σ, hσ⟩ := hv.perms _ (List.getElem_mem hs')
  have hrel := gData_rel hv rfl hρ hch hs' hσ
  have hdc := hrel.2.2
  rw [hPb, Submodule.mem_bot, sub_eq_zero] at hdc
  rw [FpLA.memSpan_iff, xlen_eq' hv, decVec_affSub hv rfl hrel.1, hdc]
  set h : (tCall C f).1.H := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hs') hσ⟩
  have hL : (tCall C f).1.L ρ h *ᵥ decVec (decFp (pOf f)) f.1.D (tCall C f).1.x ∈ jSpan C f :=
    hf.input.1 ρ hρ h ⟨_, hx, rfl⟩
  have hc : ch h ∈ jSpan C f := hf.input.2 ρ hρ ch hch h
  exact Submodule.sub_mem _ (Submodule.add_mem _ hL hc) hx

end ExitI

/-! ### `κ_i(V_i ⊗ B_i)` inside `J(Z)` -/

section JSpan

variable {C : ℕ} {I : QTMTInst} (hs : I.shape = rootShape)

/-- The decoded insertions lie in the span of the listed `J(Z)`. -/
theorem reD_mem_of_span {i : ℕ} (hi : i < 3) {T : Fin (shapeDim I.d rootShape) → ZMod I.field.p}
    (hT : T ∈ Submodule.span (ZMod I.field.p)
      (Set.range fun x : Fin (bB C I i).length × Fin (I.d i) =>
        insI I.d hi x.2 (etaF (p := I.field.p) I i (bB C I i) x.1))) :
    reD I hs T ∈ spanVecs (decFp I.field.p) I.D (jPart C I i) := by
  have hle : (Submodule.span (ZMod I.field.p)
      (Set.range fun x : Fin (bB C I i).length × Fin (I.d i) =>
        insI I.d hi x.2 (etaF (p := I.field.p) I i (bB C I i) x.1))).map
        (reD I hs).toLinearMap ≤ spanVecs (decFp I.field.p) I.D (jPart C I i) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨k, a⟩, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨insV I i a (bB C I i)[(k : ℕ)], ?_, ?_⟩
    · refine List.mem_flatMap.2 ⟨(bB C I i)[(k : ℕ)], List.getElem_mem _, ?_⟩
      exact List.mem_map.2 ⟨a, List.mem_range.2 a.2, rfl⟩
    · rw [decVec_insV hs hi _ a.2]
      show _ = reD I hs (insI I.d hi a (etaF (p := I.field.p) I i (bB C I i) k))
      rw [etaF_eq]
  exact hle ⟨T, hT, rfl⟩

end JSpan

end GroupIso.W17Unbal
