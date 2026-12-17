import GroupIso.Classical.W4AdjR.Bottom

/-!
# The single-chain algebra in characteristic two (helper for `family:binary-adjoint`)

`family:binary-adjoint` (with the argument of `family:odd-image`), for a stable
special linear or special unitary factor in characteristic `2` with `n` even. As in
`P6bOddImg.singleChain_surj'`, explicit rank-one operators replace the idempotent and the
corners of the paper:

* `absIrr_coeffs2`: the absolute irreducibility `hGT`, descended to the Hermitian matrices with
  `θ + σ θ = 1`, gives for `w, v ∈ M₀` a combination `Σ d_g ρ(g)`, `d_g ∈ K_i`, acting on `M₀`
  as `Y ↦ tr(w Y) v` modulo scalars;
* `rankOne_root2`: some `y₀ ∈ M₀ \ K_i I` has every `X ↦ tr(y₀ X) c y₀` (`c ∈ K_i`) in the
  augmentation ideal: when `|K_i| > 2`, as `Σ_g (d_g B) ρ(g) B` with the sandwich
  `B X = N X N` (`rootData2`); when `K_i = F_2`, as `R (Σ_{d_g = 1} ρ(g)) R` with
  `R = ρ(1 + N) - 1`, `y₀ = ρ((1 + N)⁻¹) v - v`;
* `dual_family2`, `trace_mul_mem_defField2`, `surj_of_rankOne2`: every chain block is a sum of
  such rank-one operators (for `SU` with the projection `Z ↦ θ Z + (θ Z)*`).

All proved.
-/

namespace GroupIso.W4AdjR

open Matrix GroupIso.Classical GroupIso.Classical.P6bOddImg

variable {K : Type} [Field K] {n : ℕ}

/-! ## Coefficients from absolute irreducibility -/

/-- **The full matrix algebra on `H` over the defining field, for one rank-one operator**
(characteristic `2`, `SL` and `SU`). -/
theorem absIrr_coeffs2 [Fintype K] [CharP K 2] (F : ClForm K n) (hV : F.Valid)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hGT : Cited.IsAbsIrredSubquot (Cited.clPairRep 2 F 0 false 0 true) Cited.traceZeroSub
      (Cited.traceZeroSub ⊓ Cited.scalarLine))
    {w v : Matrix (Fin n) (Fin n) K} (hw : w ∈ adjM0 F) (hv : v ∈ adjM0 F)
    (htr : ∀ Y ∈ adjM0 F, trace (w * Y) ∈ defField F) :
    ∃ d : F.derived →₀ K, (∀ g, d g ∈ defField F) ∧ ∀ Y ∈ adjM0 F, ∃ s : K,
      (d.sum fun g a => a • conjRep F g Y) - trace (w * Y) • v = Matrix.scalar (Fin n) s := by
  have hP0 : ∀ Y ∈ (Cited.traceZeroSub ⊓ Cited.scalarLine :
      Submodule K (Matrix (Fin n) (Fin n) K)), rankOneEnd w v Y = 0 := by
    intro Y hY
    rw [Submodule.mem_inf, mem_scalarLine] at hY
    obtain ⟨-, c, rfl⟩ := hY
    rw [rankOneEnd_apply, trace_mul_scalar_of_mem F hw, zero_smul]
  have hsum : ∀ (d : F.derived →₀ K) Y,
      (d.sum fun g a => a • Cited.clPairRep 2 F 0 false 0 true g Y) =
        d.sum fun g a => a • conjRep F g Y := fun d Y => by simp only [clPairRep_zero]
  have hscal : ∀ X ∈ (Cited.traceZeroSub ⊓ Cited.scalarLine :
      Submodule K (Matrix (Fin n) (Fin n) K)), ∃ s, X = Matrix.scalar (Fin n) s := fun X hX => by
    obtain ⟨c, hc⟩ := (mem_scalarLine.1 (Submodule.mem_inf.1 hX).2)
    exact ⟨c, hc.symm⟩
  obtain ⟨d, hd⟩ := coeffs_of_absIrred _ hGT (rankOneEnd w v)
    (fun Y _ => by rw [mem_traceZeroSub, rankOneEnd_apply, trace_smul, ((mem_adjM0 _).1 hv).2,
      smul_zero])
    (fun Y hY => by rw [hP0 Y hY]; exact zero_mem _)
  rcases hF with rfl | ⟨σ, H, rfl⟩
  · refine ⟨d, fun _ => trivial, fun Y hY => ?_⟩
    rw [← hsum]
    exact hscal _ (hd Y (mem_traceZeroSub.2 hY.2))
  · obtain ⟨hσ, hσσ, hH, hdet⟩ := id hV
    set θ := halfElt σ
    have hθ : θ + σ θ = 1 := P6bC2Adj.halfElt_spec σ hσ hσσ
    set adj := formAdjHom (σ : K →+* K) H
    have hadj : ∀ X, X ∈ adjM (.unitary σ H) ↔ adj X = X := fun X => by
      rw [adjM, mem_fixedOf]; rfl
    let Psc : AddSubgroup (Matrix (Fin n) (Fin n) K) :=
      (Matrix.scalar (Fin n) : K →+* Matrix (Fin n) (Fin n) K).toAddMonoidHom.range
    refine ⟨d.mapRange (fun a => θ * a + σ (θ * a)) (by simp),
      fun g => descent2_fixed σ hσσ (θ := θ) d g, fun Y hY => ?_⟩
    have hYP := hd Y (mem_traceZeroSub.2 hY.2)
    rw [hsum] at hYP
    obtain ⟨s, hs⟩ := hscal _ hYP
    have key := descent2_spec (P := Psc) (conjRep (.unitary σ H)) σ hθ adj
      (formAdjHom_smul _ H) (fun g X => by
        rw [conjRep_apply', conjRep_apply']
        exact formAdj_conj_eq (σ : K →+* K) H hdet g g.2.1 X)
      (fun X hX => by
        obtain ⟨c, rfl⟩ := hX
        exact ⟨σ c, (formAdjHom_scalar (σ : K →+* K) H hdet c).symm⟩)
      (fun a X hX => by
        obtain ⟨c, rfl⟩ := hX
        exact ⟨a * c, scalar_mul_eq_smul _ _⟩)
      d ((hadj Y).1 hY.1) (by
        show adj (trace (w * Y) • v) = _
        rw [formAdjHom_smul, (hadj v).1 hv.1]
        congr 1
        exact htr Y hY) ⟨s, hs.symm⟩
    obtain ⟨s', hs'⟩ := key
    exact ⟨s', hs'.symm⟩

/-! ## Dual families and the trace form -/

/-- The trace form on `M` takes values in the defining field (no division by `2`). -/
theorem trace_mul_mem_defField2 (F : ClForm K n) (hV : F.Valid)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    {w X : Matrix (Fin n) (Fin n) K} (hw : w ∈ adjM F) (hX : X ∈ adjM F) :
    trace (w * X) ∈ defField F := by
  rcases hF with rfl | ⟨σ, H, rfl⟩
  · trivial
  · obtain ⟨-, -, -, hdet⟩ := id hV
    have hadj : ∀ X, X ∈ adjM (.unitary σ H) ↔ formAdjHom (σ : K →+* K) H X = X := fun X => by
      rw [adjM, mem_fixedOf]; rfl
    change σ (trace (w * X)) = trace (w * X)
    have h := formAdjHom_trace (σ : K →+* K) H hdet (w * X)
    rw [formAdjHom_mul _ H hdet, (hadj X).1 hX, (hadj w).1 hw, trace_mul_comm] at h
    exact h.symm

/-- **Dual families for the trace form, Hermitian case, characteristic `2`**: with
`P(Z) = θ Z + (θ Z)*` (`θ + σ θ = 1`), `X = Σ_{ij} (Tr(σθ X_ij) P(E_ij) + Tr(X_ij) P(θ E_ij))`,
and the coefficients are `tr(P((σθ/θ) E_ji) X)` and `tr(P(θ⁻¹ E_ji) X)`. -/
theorem dual_family_herm2 [CharP K 2] (σ : K ≃+* K) (hσσ : ∀ c, σ (σ c) = c) {θ : K}
    (hθ : θ + σ θ = 1) (adj : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K)
    (hsmul : ∀ (c : K) X, adj (c • X) = σ c • adj X) (hinv : ∀ X, adj (adj X) = X)
    (hmul : ∀ X Y, adj (X * Y) = adj Y * adj X) (htr : ∀ X, trace (adj X) = σ (trace X)) :
    ∃ (ι : Type) (_ : Fintype ι) (w z : ι → Matrix (Fin n) (Fin n) K),
      (∀ i, adj (w i) = w i ∧ adj (z i) = z i) ∧
      ∀ X, adj X = X → X = ∑ i, trace (w i * X) • z i := by
  have hθ0 : θ ≠ 0 := fun h => by rw [h, map_zero, add_zero] at hθ; exact zero_ne_one hθ
  set P : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K := fun Z => θ • Z + adj (θ • Z)
  have hP : ∀ Z, adj (P Z) = P Z := fun Z => by simp only [P, map_add, hinv, add_comm]
  have hPtr : ∀ Z X, adj X = X → trace (P Z * X) = θ * trace (Z * X) + σ (θ * trace (Z * X)) :=
    fun Z X hX => by
      simp only [P, Matrix.add_mul, trace_add, trace_adj_mul (σ : K →+* K) adj hmul htr _ X hX,
        Matrix.smul_mul, trace_smul, smul_eq_mul]
      rfl
  have hPsmul : ∀ c Z, σ c = c → P (c • Z) = c • P Z := fun c Z hc => by
    simp only [P, hsmul, smul_add, smul_smul, hc, mul_comm c]
  have hPadd : ∀ A B, P (A + B) = P A + P B := fun A B => by
    simp only [P, smul_add, map_add]; abel
  have hPsum : ∀ (s : Finset (Fin n)) (f : Fin n → Matrix (Fin n) (Fin n) K),
      P (∑ j ∈ s, f j) = ∑ j ∈ s, P (f j) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [P]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hPadd, ih]
  refine ⟨Fin n × Fin n × Bool, inferInstance,
    fun x => P ((if x.2.2 then θ⁻¹ else σ θ * θ⁻¹) • Matrix.single x.2.1 x.1 1),
    fun x => P ((if x.2.2 then θ else 1) • Matrix.single x.1 x.2.1 1),
    fun _ => ⟨hP _, hP _⟩, fun X hX => ?_⟩
  rw [Fintype.sum_prod_type, Fintype.sum_congr _ _ (fun i => Fintype.sum_prod_type _)]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_smul, hPtr _ X hX,
    Matrix.smul_mul, trace_smul, trace_single_one_mul, smul_eq_mul]
  have hfix : ∀ x : K, σ (θ * x + σ (θ * x)) = θ * x + σ (θ * x) := fun x => by
    rw [map_add, hσσ, add_comm]
  simp only [← hPsmul _ _ (hfix _), smul_smul]
  have key : ∀ x : K, (θ * (θ⁻¹ * x) + σ (θ * (θ⁻¹ * x))) * θ +
      (θ * (σ θ * θ⁻¹ * x) + σ (θ * (σ θ * θ⁻¹ * x))) = x := by
    intro x
    have e1 : θ * (θ⁻¹ * x) = x := by field_simp
    have e2 : θ * (σ θ * θ⁻¹ * x) = σ θ * x := by field_simp
    rw [e1, e2, map_mul, hσσ]
    linear_combination x * hθ + (θ * σ x) * (CharTwo.two_eq_zero : (2 : K) = 0)
  conv_lhs => rw [show X = P X by simp only [P, hX, hsmul, ← add_smul, hθ, one_smul],
    sum_single_smul X]
  rw [hPsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hPsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hPadd, ← add_smul]
  congr 2
  rw [key]

/-- **Dual families for the trace form on `M`** (characteristic `2`, `SL` and `SU`). -/
theorem dual_family2 [CharP K 2] (F : ClForm K n) (hV : F.Valid)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H) :
    ∃ (ι : Type) (_ : Fintype ι) (w z : ι → Matrix (Fin n) (Fin n) K),
      (∀ i, w i ∈ adjM F ∧ z i ∈ adjM F) ∧ ∀ X ∈ adjM F, X = ∑ i, trace (w i * X) • z i := by
  rcases hF with rfl | ⟨σ, H, rfl⟩
  · exact dual_family_lin _ (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => AddSubgroup.mem_top _) (fun _ _ _ => rfl)
  · obtain ⟨hσ, hσσ, hH, hdet⟩ := id hV
    have hadj : ∀ X, X ∈ adjM (.unitary σ H) ↔ formAdjHom (σ : K →+* K) H X = X := fun X => by
      rw [adjM, mem_fixedOf]; rfl
    obtain ⟨ι, hι, w, z, hwz, hX⟩ := dual_family_herm2 σ hσσ (P6bC2Adj.halfElt_spec σ hσ hσσ)
      (formAdjHom (σ : K →+* K) H) (formAdjHom_smul _ H)
      (formAdjHom_inv _ hσσ H hdet 1 (one_mul 1) (by rw [one_smul]; exact hH))
      (formAdjHom_mul _ H hdet) (formAdjHom_trace _ H hdet)
    exact ⟨ι, hι, w, z, fun i => ⟨(hadj _).2 (hwz i).1, (hadj _).2 (hwz i).2⟩,
      fun X hXM => hX X ((hadj X).1 hXM)⟩

/-- **Assembly of the single-chain algebra from rank-one operators** (as
`P6bOddImg.surj_of_rankOne`). -/
theorem surj_of_rankOne2 [CharP K 2] (F : ClForm K n) (hV : F.Valid) (hn : 0 < n)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hall : ∀ w ∈ adjM0 F, ∀ y ∈ adjM0 F, RankOneAug F w y)
    (a : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K) (ha : IsChainBlock F a) :
    ∃ A ∈ conjAugIdeal F, ∀ X ∈ adjM F, A X = a X := by
  obtain ⟨ι, hι, w, z, hwz, hX⟩ := dual_family2 F hV hF
  obtain ⟨e, he, het⟩ := exists_trace_ne_zero2 F hV hn hF
  have hte : trace e ∈ defField F := trace_mem_defField F hV he
  set t := (trace e)⁻¹ • e
  have ht : t ∈ adjM F := smul_mem_adjM F (inv_mem_defField F hte) he
  have htt : trace t = 1 := by rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ het]
  have h1 : (1 : Matrix (Fin n) (Fin n) K) ∈ adjM F := by
    simpa using scalar_mem_adjM F hV (one_mem_defField F)
  have h1S : (1 : Matrix (Fin n) (Fin n) K) ∈ scalM F :=
    (mem_scalM F).2 ⟨h1, 1, by simp⟩
  have htr : ∀ i, trace (w i) ∈ defField F := fun i => trace_mem_defField F hV (hwz i).1
  set w' := fun i => w i - trace (w i) • t
  have hw' : ∀ i, w' i ∈ adjM0 F := fun i => (mem_adjM0 F).2
    ⟨sub_mem (hwz i).1 (smul_mem_adjM F (htr i) ht), by
      rw [trace_sub, trace_smul, htt, smul_eq_mul, mul_one, sub_self]⟩
  have hlin : ∀ X ∈ adjM F, a X = ∑ i, trace (w i * X) • a (z i) := fun X hXM => by
    conv_lhs => rw [hX X hXM]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      ha.1 _ (trace_mul_mem_defField2 F hV hF (hwz i).1 hXM) _ (hwz i).2
  have ha1 : ∑ i, trace (w i) • a (z i) = 0 := by
    have := hlin 1 h1
    simp only [Matrix.mul_one] at this
    rw [← this]
    exact ha.2.1 _ h1S
  choose A hA hAe using fun i => hall (w' i) (hw' i) (a (z i)) (ha.2.2 _ (hwz i).2)
  refine ⟨∑ i, A i, sum_mem fun i _ => hA i, fun X hXM => ?_⟩
  rw [LinearMap.sum_apply, hlin X hXM]
  simp only [hAe _ X hXM, w', Matrix.sub_mul, trace_sub, Matrix.smul_mul, trace_smul, sub_smul,
    Finset.sum_sub_distrib, smul_eq_mul, mul_smul]
  simp only [smul_comm _ (trace (t * X)) (a _), ← Finset.smul_sum, ha1, smul_zero, sub_zero]

/-! ## A rank-one operator -/

/-- The trace of `v` against `(1 + s N) v (1 - s N) - v`. -/
theorem trace_root_move' {Nm v : Matrix (Fin n) (Fin n) K} (hN : Nm * Nm = 0) (s : K) :
    trace (v * ((1 + s • Nm) * v * (1 + (-s) • Nm) - v)) =
      -(s * s) * trace (v * (Nm * v * Nm)) := by
  rw [W4AdjR.root_conj_expand _ _ hN]
  simp only [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul]
  rw [← Matrix.mul_assoc v Nm v, trace_mul_cycle v Nm v, ← Matrix.mul_assoc v v Nm]
  ring

/-- **A rank-one operator in the augmentation ideal** (`family:binary-adjoint`): some
`y₀ ∈ M₀ \ K_i I` with every `X ↦ tr(y₀ X) c y₀`, `c ∈ K_i`, attained on `M`. -/
theorem rankOne_root2 [Fintype K] [CharP K 2] (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hGT : Cited.IsAbsIrredSubquot (Cited.clPairRep 2 F 0 false 0 true) Cited.traceZeroSub
      (Cited.traceZeroSub ⊓ Cited.scalarLine)) :
    ∃ y₀ ∈ adjM0 F, y₀ ∉ scalM F ∧ RankOneAug' F y₀ y₀ := by
  obtain ⟨Nm, hN, hroot, ⟨v, hv, hvt⟩, hbig⟩ := rootData2 F hV hS hF
  have htrM : ∀ w ∈ adjM0 F, ∀ Y ∈ adjM0 F, trace (w * Y) ∈ defField F := fun w hw Y hY =>
    trace_mul_mem_defField2 F hV hF hw.1 hY.1
  by_cases hb : ∃ α ∈ defField F, α ≠ 0 ∧ α ≠ 1
  · have hsand := hbig hb
    obtain ⟨B, hB, hBX⟩ := hsand 1 (one_mem_defField F)
    have hB0 : ∀ X ∈ adjM F, Nm * X * Nm ∈ adjM0 F := by
      intro X hX
      refine (mem_adjM0 F).2 ⟨?_, ?_⟩
      · rw [← one_smul K (Nm * X * Nm), ← hBX X]
        exact envFp_apply_mem _ (isInv_adjM F hV) (aug_le_envFp F hB) hX
      · rw [Matrix.trace_mul_cycle, hN, Matrix.zero_mul, trace_zero]
    have hNv : Nm * v * Nm ∈ adjM0 F := hB0 v hv.1
    have hNvP : Nm * v * Nm ∉ scalM F := by
      intro hs
      obtain ⟨-, d, hd⟩ := (mem_scalM F).1 hs
      rw [← hd, trace_mul_scalar_of_mem F hv] at hvt
      exact hvt rfl
    refine ⟨Nm * v * Nm, hNv, hNvP, fun c hc => ?_⟩
    obtain ⟨d, hdk, hd⟩ := absIrr_coeffs2 F hV hF hGT hv (smul_mem_adjM0 F hc hv)
      (htrM v hv)
    choose T hT hTX using fun g => hsand (d g) (hdk g)
    refine ⟨∑ g ∈ d.support, T g * conjRep F g * B, sum_mem fun g _ =>
      aug_mul_envFp F (aug_mul_right F g (hT g)) (aug_le_envFp F hB), fun X hX => ?_⟩
    obtain ⟨s, hs⟩ := hd (Nm * X * Nm) (hB0 X hX)
    have e1 : (∑ g ∈ d.support, T g * conjRep F g * B) X =
        sandwich Nm (d.sum fun g a => a • conjRep F g (Nm * X * Nm)) := by
      rw [LinearMap.sum_apply, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hTX, hBX, one_smul, sandwich_apply,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [e1, ← sub_add_cancel (d.sum fun g a => a • conjRep F g (Nm * X * Nm))
      (trace (v * (Nm * X * Nm)) • c • v), hs, map_add, sandwich_apply, sandwich_apply,
      Matrix.mul_assoc, (Matrix.scalar_commute s (fun r => Commute.all s r) Nm).eq,
      ← Matrix.mul_assoc, hN, Matrix.zero_mul, zero_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  · -- `K_i = F_2`
    push Not at hb
    have h01 : ∀ c ∈ defField F, c = 0 ∨ c = 1 := fun c hc => by
      by_cases h0 : c = 0
      · exact Or.inl h0
      · exact Or.inr (hb c hc h0)
    have hx₀ := hroot 1 (one_mem_defField F)
    set x₀ : F.derived := ⟨_, hx₀⟩
    set R : Module.End ℤ (Matrix (Fin n) (Fin n) K) := conjRep F x₀ - 1
    set y₀ := conjRep F x₀⁻¹ v - v
    have hRM : ∀ X ∈ adjM F, R X ∈ adjM0 F := fun X hX => (mem_adjM0 F).2
      ⟨sub_mem (conjRep_mem_adjM F hV _ hX) hX, by
        simp only [R, LinearMap.sub_apply, one_apply_eq_self, trace_sub, trace_conjRep,
          sub_self]⟩
    have hy₀ : y₀ ∈ adjM0 F := sub_mem (isInv_adjM0 F hV _ v hv) hv
    have hy₀t : trace (v * y₀) ≠ 0 := by
      have e : conjRep F x₀⁻¹ v = (1 + (-1 : K) • Nm) * v * (1 + (-(-1 : K)) • Nm) := by
        rw [conjRep_inv_apply, neg_neg]; rfl
      simp only [y₀]
      rw [e, trace_root_move' hN]
      simpa using hvt
    have hy₀S : y₀ ∉ scalM F := by
      intro hs
      obtain ⟨-, d, hd⟩ := (mem_scalM F).1 hs
      rw [← hd, trace_mul_scalar_of_mem F hv] at hy₀t
      exact hy₀t rfl
    refine ⟨y₀, hy₀, hy₀S, fun c hc => ?_⟩
    rcases h01 c hc with rfl | rfl
    · rw [zero_smul]; exact rankOneAug_zero F y₀
    rw [one_smul]
    -- `E = Σ_{d_g = 1} ρ(g)` acts on `M₀` as `Y ↦ tr(v Y) v'` modulo scalars
    set v' := -conjRep F x₀⁻¹ v
    have hv' : v' ∈ adjM0 F := neg_mem (isInv_adjM0 F hV _ v hv)
    obtain ⟨d, hdk, hd⟩ := absIrr_coeffs2 F hV hF hGT hv hv' (htrM v hv)
    have hd1 : ∀ g ∈ d.support, d g = 1 := fun g hg =>
      (h01 _ (hdk g)).resolve_left (Finsupp.mem_support_iff.1 hg)
    set E : Module.End ℤ (Matrix (Fin n) (Fin n) K) := ∑ g ∈ d.support, conjRep F g
    have hE : E ∈ envFp (conjRep F) := sum_mem fun g _ => AddSubgroup.subset_closure ⟨g, rfl⟩
    have hEY : ∀ Y, E Y = d.sum fun g a => a • conjRep F g Y := fun Y => by
      rw [LinearMap.sum_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun g hg => by rw [hd1 g hg, one_smul]
    refine ⟨R * E * R, aug_mul_envFp F (aug_mul_envFp F (sub_one_mem_aug F x₀) hE)
      (aug_le_envFp F (sub_one_mem_aug F x₀)), fun X hX => ?_⟩
    obtain ⟨s, hs⟩ := hd (R X) (hRM X hX)
    have hRs : R (Matrix.scalar (Fin n) s) = 0 := by
      simp only [R, LinearMap.sub_apply, one_apply_eq_self, conjRep_scalar, sub_self]
    have hRv' : R v' = y₀ := by
      simp only [R, v', y₀, LinearMap.sub_apply, one_apply_eq_self, map_neg]
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      abel
    have htrR : trace (v * R X) = trace (y₀ * X) := by
      simp only [R, y₀, LinearMap.sub_apply, one_apply_eq_self, Matrix.mul_sub, Matrix.sub_mul,
        trace_sub]
      congr 1
      rw [trace_conjRep_mul, inv_inv]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hEY, ← sub_add_cancel
      (d.sum fun g a => a • conjRep F g (R X)) (trace (v * R X) • v'), hs, map_add, hRs, zero_add]
    rw [show R (trace (v * R X) • v') = trace (v * R X) • R v' by
      simp only [R, LinearMap.sub_apply, one_apply_eq_self, conjRep_smul, smul_sub], hRv',
      htrR]

end GroupIso.W4AdjR
