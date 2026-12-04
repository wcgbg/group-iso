import GroupIso.Classical.W4AdjR.RootSU

/-!
# The simple middle factor in characteristic two (helper for `family:binary-adjoint`)

`family:binary-adjoint`, for a stable special linear or special unitary factor in characteristic `2`:

* `rootData2`: the root data of `sl_rootData2`, `su_rootData2` for any stable such factor;
* `trans_descent2`, `descent2_spec`: descent to the Hermitian matrices with the coefficients
  `θ c + σ(θ c)`, `θ + σ θ = 1` (in place of the average `(c + σ c)/2`);
* `adjM0_trans2`: the absolute irreducibility `hGT` of `M₀/(M₀ ∩ K I)` moves every
  `x ∈ M₀ \ K_i I` to every `y ∈ M₀` with coefficients in `K_i`;
* `adjM0_simple2`: `H = M₀/(M₀ ∩ K_i I)` is nontrivial and simple over `F_2` (`simple_crit` with
  the sandwich `X ↦ N X N` when `|K_i| > 2`, with the identity when `K_i = F_2`);
* `chain_semisimple2`: for `n` odd, `M` is semisimple (as `P6bOddImg.chain_semisimple'`).

All proved.
-/

namespace GroupIso.W4AdjR

open Matrix GroupIso.Classical GroupIso.Classical.P6bOddImg

variable {K : Type} [Field K] {n : ℕ}

/-- **Root data of a stable special linear or special unitary factor in characteristic `2`**. -/
theorem rootData2 [Fintype K] [CharP K 2] (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H) :
    ∃ Nm : Matrix (Fin n) (Fin n) K, ∃ hN : Nm * Nm = 0,
      (∀ s ∈ defField F, rootUnit Nm hN s ∈ F.derived) ∧
      (∃ v ∈ adjM0 F, trace (v * (Nm * v * Nm)) ≠ 0) ∧
      ((∃ α ∈ defField F, α ≠ 0 ∧ α ≠ 1) → ∀ c ∈ defField F,
        ∃ A ∈ conjAugIdeal F, ∀ X, A X = c • (Nm * X * Nm)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 + 2 := ⟨n - 4, by have := hS.1; omega⟩
  rcases hF with rfl | ⟨σ, H, rfl⟩
  · obtain ⟨Nm, hN, h1, h2, h3⟩ := sl_rootData2 (K := K) m
    exact ⟨Nm, hN, h1, h2, fun ⟨α, _, hα⟩ => h3 ⟨α, hα⟩⟩
  · exact su_rootData2 m σ H hV

/-! ## Descent with `θ + σ θ = 1` -/

section Descent

variable {D W : Type*} [Group D] [AddCommGroup W] [Module K W]

/-- **Descent of coefficients to the fixed field, characteristic-free form with `θ + σ θ = 1`**:
if `Σ d_g ρ(g) x ≡ y` modulo `P` for `adj`-fixed `x`, `y`, so do the coefficients
`θ d_g + σ(θ d_g)`. -/
theorem descent2_spec (ρ : Representation ℤ D W) (σ : K ≃+* K) {θ : K} (hθ : θ + σ θ = 1)
    (adj : W →+ W) (hadj_smul : ∀ (c : K) x, adj (c • x) = σ c • adj x)
    (hadj_ρ : ∀ g x, adj (ρ g x) = ρ g (adj x)) {P : AddSubgroup W}
    (hPadj : ∀ x ∈ P, adj x ∈ P) (hPK : ∀ (c : K), ∀ x ∈ P, c • x ∈ P) (d : D →₀ K) {x y : W}
    (hx : adj x = x) (hy : adj y = y) (h : (d.sum fun g a => a • ρ g x) - y ∈ P) :
    ((d.mapRange (fun a => θ * a + σ (θ * a)) (by simp)).sum fun g a => a • ρ g x) - y ∈ P := by
  set z := (d.sum fun g a => a • ρ g x) - y
  have hadjz : adj (θ • z) = σ θ • ((d.sum fun g a => σ a • ρ g x) - y) := by
    simp only [z, hadj_smul, map_sub, hy, map_finsuppSum, hadj_ρ, hx]
  have e : ((d.mapRange (fun a => θ * a + σ (θ * a)) (by simp)).sum fun g a => a • ρ g x) - y =
      θ • z + adj (θ • z) := by
    rw [hadjz]
    simp only [z]
    rw [Finsupp.sum_mapRange_index (h := fun g a => a • ρ g x) (fun g => zero_smul K (ρ g x))]
    simp only [Finsupp.sum, smul_sub, Finset.smul_sum, smul_smul, add_smul,
      Finset.sum_add_distrib, map_mul]
    have hy' : y = θ • y + σ θ • y := by rw [← add_smul, hθ, one_smul]
    conv_lhs => rw [hy']
    abel
  rw [e]
  exact add_mem (hPK θ z h) (hPadj _ (hPK θ z h))

omit [Group D] in
theorem descent2_fixed (σ : K ≃+* K) (hσσ : ∀ c, σ (σ c) = c) {θ : K} (d : D →₀ K) (g : D) :
    σ ((d.mapRange (fun a => θ * a + σ (θ * a)) (by simp)) g) =
      (d.mapRange (fun a => θ * a + σ (θ * a)) (by simp)) g := by
  simp only [Finsupp.mapRange_apply, map_add, hσσ]
  ring

end Descent

/-! ## Transitivity on `H` -/

/-- **Transitivity on `H`** in characteristic `2` (from the absolute irreducibility `hGT`; for
`SU` by descent to the Hermitian matrices with `θ + σ θ = 1`). -/
theorem adjM0_trans2 [Fintype K] [CharP K 2] (F : ClForm K n) (hV : F.Valid)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hGT : Cited.IsAbsIrredSubquot (Cited.clPairRep 2 F 0 false 0 true) Cited.traceZeroSub
      (Cited.traceZeroSub ⊓ Cited.scalarLine))
    {x y : Matrix (Fin n) (Fin n) K} (hx : x ∈ adjM0 F) (hxP : x ∉ adjM0 F ⊓ scalM F)
    (hy : y ∈ adjM0 F) :
    ∃ c : F.derived →₀ K, (∀ g, c g ∈ defField F) ∧
      (c.sum fun g a => a • conjRep F g x) - y ∈ adjM0 F ⊓ scalM F := by
  rcases hF with rfl | ⟨σ, H, rfl⟩
  · refine trans_of_iff _ hGT (fun X => ?_) (fun X => ?_) (fun _ => trivial) hx hxP hy
    · rw [mem_traceZeroSub, mem_adjM0]
      exact ⟨fun h => ⟨AddSubgroup.mem_top _, h⟩, fun h => h.2⟩
    · rw [Submodule.mem_inf, mem_traceZeroSub, mem_scalarLine]
      exact ⟨fun h => ⟨⟨AddSubgroup.mem_top _, h.1⟩, AddSubgroup.mem_top _, h.2⟩,
        fun h => ⟨h.1.2, h.2.2⟩⟩
  · obtain ⟨hσ, hσσ, hH, hdet⟩ := id hV
    set θ := halfElt σ
    have hθ : θ + σ θ = 1 := P6bC2Adj.halfElt_spec σ hσ hσσ
    set adj := formAdjHom (σ : K →+* K) H
    have hadj : ∀ X, X ∈ adjM (.unitary σ H) ↔ adj X = X := fun X => by
      rw [adjM, mem_fixedOf]; rfl
    have hxN : x ∈ (Cited.traceZeroSub : Submodule K (Matrix (Fin n) (Fin n) K)) :=
      mem_traceZeroSub.2 hx.2
    have hyN : y ∈ (Cited.traceZeroSub : Submodule K (Matrix (Fin n) (Fin n) K)) :=
      mem_traceZeroSub.2 hy.2
    have hxP' : x ∉ (Cited.traceZeroSub ⊓ Cited.scalarLine :
        Submodule K (Matrix (Fin n) (Fin n) K)) := by
      intro h
      rw [Submodule.mem_inf, mem_traceZeroSub, mem_scalarLine] at h
      exact hxP ⟨hx, hx.1, h.2⟩
    obtain ⟨c, hc⟩ := P6bOddImg.trans_of_absIrred _ hGT hxN hxP' hyN
    simp only [clPairRep_zero] at hc
    -- the scalar trace-zero matrices, as an additive subgroup closed under `K` and `adj`
    let Ps : AddSubgroup (Matrix (Fin n) (Fin n) K) :=
      (Cited.traceZeroSub ⊓ Cited.scalarLine : Submodule K (Matrix (Fin n) (Fin n) K)).toAddSubgroup
    have hPsadj : ∀ X ∈ Ps, adj X ∈ Ps := by
      intro X hX
      change X ∈ (Cited.traceZeroSub ⊓ Cited.scalarLine :
        Submodule K (Matrix (Fin n) (Fin n) K)) at hX
      change adj X ∈ (Cited.traceZeroSub ⊓ Cited.scalarLine :
        Submodule K (Matrix (Fin n) (Fin n) K))
      rw [Submodule.mem_inf, mem_traceZeroSub, mem_scalarLine] at hX ⊢
      obtain ⟨ht, d, rfl⟩ := hX
      refine ⟨?_, σ d, ?_⟩
      · rw [formAdjHom_trace _ H hdet, ht, map_zero]
      · exact (formAdjHom_scalar (σ : K →+* K) H hdet d).symm
    have key := descent2_spec (P := Ps) (conjRep (.unitary σ H)) σ hθ adj (formAdjHom_smul _ H)
      (fun g X => by
        rw [conjRep_apply', conjRep_apply']
        exact formAdj_conj_eq (σ : K →+* K) H hdet g g.2.1 X) hPsadj
      (fun a X hX => show a • X ∈ (Cited.traceZeroSub ⊓ Cited.scalarLine :
        Submodule K (Matrix (Fin n) (Fin n) K)) from Submodule.smul_mem _ a hX) c ((hadj x).1 hx.1) ((hadj y).1 hy.1) hc
    refine ⟨_, descent2_fixed σ hσσ (θ := θ) c, ?_⟩
    change _ ∈ (Cited.traceZeroSub ⊓ Cited.scalarLine :
      Submodule K (Matrix (Fin n) (Fin n) K)) at key
    rw [Submodule.mem_inf, mem_traceZeroSub, mem_scalarLine] at key
    have hz : ((c.mapRange (fun a => θ * a + σ (θ * a)) (by simp)).sum fun g a =>
        a • conjRep (.unitary σ H) g x) - y ∈ adjM (.unitary σ H) := by
      refine sub_mem (sum_mem fun g _ => ?_) hy.1
      exact smul_mem_adjM _ (descent2_fixed σ hσσ (θ := θ) c g) (conjRep_mem_adjM _ hV g hx.1)
    exact ⟨⟨hz, key.1⟩, hz, key.2⟩

/-! ## Simplicity of `H` -/

theorem conjRep_root (F : ClForm K n) {Nm : Matrix (Fin n) (Fin n) K} (hN : Nm * Nm = 0) {s : K}
    (hs : rootUnit Nm hN s ∈ F.derived) (X : Matrix (Fin n) (Fin n) K) :
    conjRep F ⟨_, hs⟩ X = (1 + s • Nm) * X * (1 + (-s) • Nm) := rfl

theorem trace_mul_scalar' {v : Matrix (Fin n) (Fin n) K} (hv : trace v = 0) (d : K) :
    trace (v * Matrix.scalar (Fin n) d) = 0 := by
  rw [show v * Matrix.scalar (Fin n) d = d • v by
    rw [← (Matrix.scalar_commute d (fun r => Commute.all d r) v).eq, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul], trace_smul, hv,
    smul_zero]

/-- **The simple middle factor `H`, over `F_2`** (`family:binary-adjoint`): `M₀/(M₀ ∩ K_i I)` is
nontrivial, and every invariant additive subgroup between `M₀ ∩ K_i I` and `M₀` is one of them.
From `P6bOddImg.simple_crit` with the transitivity `adjM0_trans2` and, when `|K_i| > 2`, the
sandwich `X ↦ N X N` of `rootData2` (its `K_i`-multiples are in the augmentation ideal), or, when
`K_i = F_2`, the identity. -/
theorem adjM0_simple2 [Fintype K] [CharP K 2] (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hGT : Cited.IsAbsIrredSubquot (Cited.clPairRep 2 F 0 false 0 true) Cited.traceZeroSub
      (Cited.traceZeroSub ⊓ Cited.scalarLine)) :
    (∃ v ∈ adjM0 F, v ∉ scalM F) ∧
    (∃ g, ∃ x ∈ adjM0 F, conjRep F g x - x ∉ adjM0 F ⊓ scalM F) ∧
    ∀ X : AddSubgroup (Matrix (Fin n) (Fin n) K), adjM0 F ⊓ scalM F ≤ X → X ≤ adjM0 F →
      IsInv (conjRep F) X → X = adjM0 F ⊓ scalM F ∨ X = adjM0 F := by
  obtain ⟨Nm, hN, hroot, ⟨v, hv, hvt⟩, hbig⟩ := rootData2 F hV hS hF
  have hP : IsInv (conjRep F) (adjM0 F ⊓ scalM F) := fun g x hx =>
    ⟨isInv_adjM0 F hV g x hx.1, isInv_scalM F g x hx.2⟩
  have hvt0 : trace v = 0 := ((mem_adjM0 F).1 hv).2
  -- `v` is not scalar
  have hvS : v ∉ scalM F := by
    intro h
    obtain ⟨-, d, rfl⟩ := (mem_scalM F).1 h
    apply hvt
    rw [Matrix.mul_assoc, (Matrix.scalar_commute d (fun r => Commute.all d r) Nm).eq,
      ← Matrix.mul_assoc Nm, hN, Matrix.zero_mul, Matrix.mul_zero, trace_zero]
  -- the root element `1 + N` moves `v` outside the scalars
  have hx₀ := hroot 1 (one_mem_defField F)
  have hmove : conjRep F ⟨_, hx₀⟩ v - v ∉ adjM0 F ⊓ scalM F := by
    rintro ⟨-, hs⟩
    obtain ⟨-, d, hd⟩ := (mem_scalM F).1 hs
    rw [conjRep_root, W4AdjR.root_conj_expand _ _ hN] at hd
    have h1 := congrArg (fun Z => trace (v * Z)) hd
    rw [trace_mul_scalar' hvt0] at h1
    apply hvt
    simp only [one_smul, one_mul, Matrix.mul_sub, trace_sub] at h1
    rw [← Matrix.mul_assoc v Nm v, trace_mul_cycle v Nm v, ← Matrix.mul_assoc v v Nm,
      sub_self, zero_sub] at h1
    exact neg_eq_zero.1 h1.symm
  refine ⟨⟨v, hv, hvS⟩, ⟨_, v, hv, hmove⟩, fun X hPX hXN hX => ?_⟩
  by_cases hb : ∃ α ∈ defField F, α ≠ 0 ∧ α ≠ 1
  · -- the sandwich
    have hsand := hbig hb
    obtain ⟨A₁, hA₁, hA₁X⟩ := hsand 1 (one_mem_defField F)
    have hBv : Nm * v * Nm ∈ adjM0 F := by
      rw [← one_smul K (Nm * v * Nm), ← hA₁X v]
      exact envFp_apply_mem _ (isInv_adjM0 F hV) (aug_le_envFp F hA₁) hv
    have hBvP : Nm * v * Nm ∉ adjM0 F ⊓ scalM F := by
      rintro ⟨-, hs⟩
      obtain ⟨-, d, hd⟩ := (mem_scalM F).1 hs
      rw [← hd, trace_mul_scalar' hvt0] at hvt
      exact hvt rfl
    refine simple_crit (conjRep F) (defField F) (fun a ha b hb => mul_mem_defField F ha hb)
      (conjRep_smul F) (isInv_adjM0 F hV) hP ?_
      (fun x hx hxP y hy => adjM0_trans2 F hV hF hGT hx hxP hy)
      (sandwich Nm) (fun c X => by
        rw [sandwich_apply, sandwich_apply, Matrix.mul_smul, Matrix.smul_mul]) ?_ hv hBv hBvP ?_
      X hPX hXN hX
    · rintro c hc x ⟨hx0, hxs⟩
      obtain ⟨-, d, rfl⟩ := (mem_scalM F).1 hxs
      refine ⟨(mem_adjM0 F).2 ⟨smul_mem_adjM F hc hx0.1, ?_⟩,
        (mem_scalM F).2 ⟨smul_mem_adjM F hc hx0.1, c * d, ?_⟩⟩
      · rw [trace_smul, ((mem_adjM0 F).1 hx0).2, smul_zero]
      · rw [map_mul, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul,
          Matrix.diagonal_mul_diagonal]
    · rintro x ⟨-, hs⟩
      obtain ⟨-, d, rfl⟩ := (mem_scalM F).1 hs
      rw [sandwich_apply, Matrix.mul_assoc,
        (Matrix.scalar_commute d (fun r => Commute.all d r) Nm).eq, ← Matrix.mul_assoc, hN,
        Matrix.zero_mul]
      exact zero_mem _
    · intro c hc
      obtain ⟨A, hA, hAX⟩ := hsand c hc
      exact ⟨A, aug_le_envFp F hA, fun x _ => by rw [hAX, sandwich_apply, sub_self]; exact zero_mem _⟩
  · -- `K_i = F_2`: the identity
    push Not at hb
    have h01 : ∀ c ∈ defField F, c = 0 ∨ c = 1 := fun c hc => by
      by_cases h0 : c = 0
      · exact Or.inl h0
      · exact Or.inr (hb c hc h0)
    refine simple_crit (conjRep F) (defField F) (fun a ha b hb => mul_mem_defField F ha hb)
      (conjRep_smul F) (isInv_adjM0 F hV) hP ?_
      (fun x hx hxP y hy => adjM0_trans2 F hV hF hGT hx hxP hy)
      (AddMonoidHom.id _) (fun c X => rfl) (fun x hx => hx) hv hv (fun h => hvS h.2) ?_
      X hPX hXN hX
    · rintro c hc x hx
      rcases h01 c hc with rfl | rfl
      · rw [zero_smul]; exact zero_mem _
      · rw [one_smul]; exact hx
    · intro c hc
      rcases h01 c hc with rfl | rfl
      · exact ⟨0, zero_mem _, fun x _ => by simp⟩
      · refine ⟨1, ?_, fun x _ => by simp⟩
        rw [← map_one (conjRep F)]
        exact AddSubgroup.subset_closure ⟨1, rfl⟩

end GroupIso.W4AdjR
