import GroupIso.Classical.W4AdjR.Chain

/-!
# The bottom extension and the cardinality in characteristic two (helper for
`family:binary-adjoint`)

`family:adjoint-modules`, for a stable special linear or special unitary factor in characteristic `2`
with `n` even; the counterparts of `P6bOddImg.compl_smul_mem`, `exists_dual_elt`,
`bottom_contra` and `chain_card'`:

* `chain_bottom_nonsplit2`: no invariant complement of `K_i I` in `M₀`, by the trace pairing
  argument (`family:binary-adjoint`, "the nonsplitting argument in Proposition `family:odd-image`
  applies without a change of characteristic"); for `SU` the dual element is symmetrized with
  `θ + σ θ = 1` (`exists_dual_herm2`) instead of `1/2`;
* `chain_card2`: `|M₀| = |K_i I|^{n² - 1}`, with `|Mat(n, K)| = |M|²` for `SU` from
  `card_fixed_sq2` (`x = (σθ x + θ x*) + θ (x + x*)`).

All proved.
-/

namespace GroupIso.W4AdjR

open Matrix GroupIso.Classical GroupIso.Classical.P6bOddImg

variable {K : Type} [Field K] {n : ℕ}

/-! ## The bottom extension -/

/-- **Step 1: an invariant complement of `K_i I` in `M₀` is a `K_i`-subspace** (as
`P6bOddImg.compl_smul_mem`, with `adjM0_simple2`). -/
theorem compl_smul_mem2 [Fintype K] [CharP K 2] (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hGT : Cited.IsAbsIrredSubquot (Cited.clPairRep 2 F 0 false 0 true) Cited.traceZeroSub
      (Cited.traceZeroSub ⊓ Cited.scalarLine)) (hdiv : 2 ∣ n)
    {Y : AddSubgroup (Matrix (Fin n) (Fin n) K)} (hY : IsInv (conjRep F) Y) (hYN : Y ≤ adjM0 F)
    (hYP : Y ⊓ scalM F = ⊥) (hYP' : Y ⊔ scalM F = adjM0 F) {c : K} (hc : c ∈ defField F)
    {y : Matrix (Fin n) (Fin n) K} (hy : y ∈ Y) : c • y ∈ Y := by
  have hle := scalM_le_adjM0 (p := 2) F hdiv
  have hP : adjM0 F ⊓ scalM F = scalM F := inf_eq_right.2 hle
  obtain ⟨-, ⟨g₀, x₀, hx₀, hx₀P⟩, hsimp⟩ := adjM0_simple2 F hV hS hF hGT
  rw [hP] at hsimp hx₀P
  set S := {x | ∃ g, ∃ y ∈ Y, conjRep F g y - y = x}
  set A := AddSubgroup.closure S
  have hAY : A ≤ Y :=
    (AddSubgroup.closure_le _).2 fun x ⟨g, y, hy, hx⟩ => hx ▸ sub_mem (hY g y hy) hy
  have hA : IsInv (conjRep F) A := by
    intro h x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, y, hy, rfl⟩ := hx
      have e : conjRep F h (conjRep F g y - y) =
          (conjRep F (h * g) y - y) - (conjRep F h y - y) := by
        rw [map_sub, map_mul, mul_apply_eq_comp]; abel
      rw [e]
      exact sub_mem (AddSubgroup.subset_closure ⟨_, y, hy, rfl⟩)
        (AddSubgroup.subset_closure ⟨_, y, hy, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | neg a _ ha => rw [map_neg]; exact neg_mem ha
  have hYA : Y ≤ A := by
    rcases hsimp (A ⊔ scalM F) le_sup_right (sup_le (hAY.trans hYN) hle)
      (isInv_sup _ hA (isInv_scalM F)) with h | h
    · exfalso
      apply hx₀P
      rw [← hYP'] at hx₀
      obtain ⟨y, hy, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 hx₀
      have hyA : conjRep F g₀ y - y ∈ Y ⊓ scalM F :=
        AddSubgroup.mem_inf.2 ⟨sub_mem (hY g₀ y hy) hy, h ▸ AddSubgroup.mem_sup_left
          (AddSubgroup.subset_closure ⟨g₀, y, hy, rfl⟩)⟩
      rw [hYP, AddSubgroup.mem_bot] at hyA
      rw [map_add, scalM_le_fixedSub F hs g₀, add_sub_add_right_eq_sub, hyA]
      exact zero_mem _
    · intro y hy
      have : y ∈ A ⊔ scalM F := h ▸ hYN hy
      obtain ⟨a, ha, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 this
      have hs0 : s ∈ Y ⊓ scalM F := AddSubgroup.mem_inf.2 ⟨by
        have := sub_mem hy (hAY ha); rwa [add_sub_cancel_left] at this, hs⟩
      rw [hYP, AddSubgroup.mem_bot] at hs0
      rw [hs0, add_zero]
      exact ha
  have hcA : ∀ a ∈ A, c • a ∈ Y := by
    intro a ha
    induction ha using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, y, hy, rfl⟩ := hx
      have hcy : c • y ∈ Y ⊔ scalM F := by
        rw [hYP']
        exact (mem_adjM0 F).2 ⟨smul_mem_adjM F hc (hYN hy).1, by
          rw [trace_smul, ((mem_adjM0 F).1 (hYN hy)).2, smul_zero]⟩
      obtain ⟨y', hy', s, hs, hys⟩ := AddSubgroup.mem_sup.1 hcy
      rw [smul_sub, ← conjRep_smul, ← hys, map_add, scalM_le_fixedSub F hs g,
        add_sub_add_right_eq_sub]
      exact sub_mem (hY g y' hy') hy'
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | neg a _ ha => rw [smul_neg]; exact neg_mem ha
  exact hcA y (hYA hy)

/-- **The dual element for a Hermitian form adjoint, characteristic `2`** (`θ + σ θ = 1`):
`Y + θ Y` is a `K`-subspace complementary to `K I` in the trace-zero matrices, and the dual
element `z₁` of `exists_dual_scalar` symmetrizes to `θ z₁ + (θ z₁)*`. -/
theorem exists_dual_herm2 [CharP K 2] (hdiv : 2 ∣ n) (hn : 0 < n)
    (σ : K ≃+* K) (hσσ : ∀ c, σ (σ c) = c) (θ : K) (hθ : θ + σ θ = 1)
    (adj : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K)
    (hsmul : ∀ (c : K) X, adj (c • X) = σ c • adj X) (hinv : ∀ X, adj (adj X) = X)
    (hmul : ∀ X Y, adj (X * Y) = adj Y * adj X) (htr : ∀ X, trace (adj X) = σ (trace X))
    (hsc : ∀ c, adj (Matrix.scalar (Fin n) c) = Matrix.scalar (Fin n) (σ c))
    (Y : AddSubgroup (Matrix (Fin n) (Fin n) K)) (hYsa : ∀ y ∈ Y, adj y = y)
    (hY0 : ∀ y ∈ Y, trace y = 0) (hYK : ∀ (c : K), σ c = c → ∀ y ∈ Y, c • y ∈ Y)
    (hYP : ∀ c, Matrix.scalar (Fin n) c ∈ Y → c = 0)
    (hYspan : ∀ m, adj m = m → trace m = 0 → ∃ c, m - Matrix.scalar (Fin n) c ∈ Y) :
    ∃ z, adj z = z ∧ (∀ y ∈ Y, trace (z * y) = 0) ∧ trace z = 1 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h2m : ∀ X : Matrix (Fin n) (Fin n) K, X + X = 0 := fun X => by
    rw [← two_smul K X, h2, zero_smul]
  have hneg : ∀ X : Matrix (Fin n) (Fin n) K, -X = X := fun X => by
    rw [neg_eq_iff_add_eq_zero, h2m]
  have hθ' : θ - σ θ = 1 := by
    rw [sub_eq_add_neg, show -σ θ = σ θ from by rw [neg_eq_iff_add_eq_zero, CharTwo.add_self_eq_zero], hθ]
  let Tθ : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => θ • X, map_zero' := smul_zero _, map_add' := smul_add _ }
  set Y' := Y ⊔ Y.map Tθ
  have hmem : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ + θ • y₂ ∈ Y' := fun y₁ h₁ y₂ h₂ =>
    AddSubgroup.add_mem_sup h₁ (AddSubgroup.mem_map_of_mem Tθ h₂)
  have hdec : ∀ x ∈ Y', ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, x = y₁ + θ • y₂ := fun x hx => by
    obtain ⟨y₁, h₁, w, hw, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨y₂, h₂, rfl⟩ := AddSubgroup.mem_map.1 hw
    exact ⟨y₁, h₁, y₂, h₂, rfl⟩
  -- `c = α + θ β` with `α, β` fixed by `σ`
  have hsplit : ∀ c : K, ∃ α β : K, σ α = α ∧ σ β = β ∧ c = α + θ * β := fun c => by
    refine ⟨c - θ * (c - σ c), c - σ c, ?_, ?_, by ring⟩
    · rw [map_sub, map_mul, map_sub, hσσ]
      linear_combination (c - σ c) * hθ
    · rw [map_sub, hσσ]
      linear_combination (σ c - c) * (CharTwo.two_eq_zero : (2 : K) = 0)
  -- `θ² = θ - θ σ(θ)` with `θ σ(θ)` fixed
  have hθθ : θ * θ = θ - θ * σ θ := by linear_combination θ * hθ
  have hN : σ (θ * σ θ) = θ * σ θ := by rw [map_mul, hσσ, mul_comm]
  obtain ⟨z₁, hz₁Y, hz₁t⟩ := exists_dual_scalar hdiv hn Y' (fun c x hx => by
      obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := hdec x hx
      obtain ⟨α, β, hα, hβ, rfl⟩ := hsplit c
      have e : (α + θ * β) • (y₁ + θ • y₂) =
          (α • y₁ - ((θ * σ θ) * β) • y₂) + θ • (β • y₁ + α • y₂ + β • y₂) := by
        rw [show θ * σ θ = θ - θ * θ by linear_combination θ * hθ]
        module
      rw [e]
      have hfix : σ (θ * σ θ * β) = θ * σ θ * β := by rw [map_mul, hN, hβ]
      exact hmem _ (sub_mem (hYK α hα y₁ h₁) (hYK _ hfix y₂ h₂)) _
        (add_mem (add_mem (hYK β hβ y₁ h₁) (hYK α hα y₂ h₂)) (hYK β hβ y₂ h₂)))
    (fun x hx => by
      obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := hdec x hx
      rw [trace_add, trace_smul, hY0 y₁ h₁, hY0 y₂ h₂, smul_zero, add_zero])
    (fun c hc => by
      obtain ⟨y₁, h₁, y₂, h₂, hys⟩ := hdec _ hc
      have h1 := congrArg adj hys
      rw [hsc, map_add, hsmul, hYsa y₁ h₁, hYsa y₂ h₂] at h1
      -- `y₂ = (c - σ c) I`
      have e₂ : y₂ = Matrix.scalar (Fin n) (c - σ c) := by
        rw [map_sub, hys, h1, show y₁ + θ • y₂ - (y₁ + σ θ • y₂) = (θ - σ θ) • y₂ by module,
          hθ', one_smul]
      have hb := hYP _ (e₂ ▸ h₂)
      rw [e₂, hb, map_zero, smul_zero, add_zero] at hys
      exact hYP c (hys ▸ h₁))
    (fun m hm => by
      set B := m + adj m
      set A := σ θ • m + θ • adj m
      have hB : adj B = B := by simp only [B, map_add, hinv, add_comm]
      have hA : adj A = A := by
        simp only [A, map_add, hsmul, hinv, hσσ]; rw [add_comm]
      have hBt : trace B = 0 := by
        simp only [B, trace_add, htr, hm, map_zero, add_zero]
      have hAt : trace A = 0 := by
        simp only [A, trace_add, trace_smul, htr, hm, map_zero, smul_zero, add_zero]
      obtain ⟨a, ha⟩ := hYspan A hA hAt
      obtain ⟨b, hb⟩ := hYspan B hB hBt
      refine ⟨a + θ * b, ?_⟩
      have hm2 : A + θ • B = m := by
        simp only [A, B, smul_add]
        rw [add_comm (θ • m), ← add_assoc, add_assoc (σ θ • m), h2m, add_zero, ← add_smul,
          add_comm, hθ, one_smul]
      have e : m - Matrix.scalar (Fin n) (a + θ * b) =
          (A - Matrix.scalar (Fin n) a) + θ • (B - Matrix.scalar (Fin n) b) := by
        rw [map_add, scalar_mul_eq_smul, ← hm2]
        module
      rw [e]
      exact hmem _ ha _ hb)
  refine ⟨θ • z₁ + adj (θ • z₁), ?_, fun y hy => ?_, ?_⟩
  · rw [map_add, hinv, add_comm]
  · have h1 : trace (z₁ * y) = 0 := hz₁Y y (AddSubgroup.mem_sup_left hy)
    rw [Matrix.add_mul, trace_add, trace_adj_mul (σ : K →+* K) adj hmul htr _ y (hYsa y hy),
      Matrix.smul_mul, trace_smul, h1, smul_zero, map_zero, add_zero]
  · rw [trace_add, htr, trace_smul, hz₁t, smul_eq_mul, mul_one]
    exact hθ

/-- **Step 2 of the bottom extension**: an element of `M` of trace `1` orthogonal to an invariant
complement `Y` of `K_i I` in `M₀` (as `P6bOddImg.exists_dual_elt`). -/
theorem exists_dual_elt2 [Fintype K] [CharP K 2] (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hGT : Cited.IsAbsIrredSubquot (Cited.clPairRep 2 F 0 false 0 true) Cited.traceZeroSub
      (Cited.traceZeroSub ⊓ Cited.scalarLine)) (hdiv : 2 ∣ n)
    {Y : AddSubgroup (Matrix (Fin n) (Fin n) K)} (hY : IsInv (conjRep F) Y) (hYN : Y ≤ adjM0 F)
    (hYP : Y ⊓ scalM F = ⊥) (hYP' : Y ⊔ scalM F = adjM0 F) :
    ∃ z ∈ adjM F, (∀ y ∈ Y, trace (z * y) = 0) ∧ trace z ≠ 0 := by
  have hn : 0 < n := by have := hS.1; omega
  have hsm : ∀ c ∈ defField F, ∀ y ∈ Y, c • y ∈ Y := fun c hc y hy =>
    compl_smul_mem2 F hV hS hF hGT hdiv hY hYN hYP hYP' hc hy
  have hYM : ∀ y ∈ Y, y ∈ adjM F := fun y hy => ((mem_adjM0 F).1 (hYN hy)).1
  have hY0 : ∀ y ∈ Y, trace y = 0 := fun y hy => ((mem_adjM0 F).1 (hYN hy)).2
  have hYsc : ∀ c, Matrix.scalar (Fin n) c ∈ Y → c = 0 := fun c hc => by
    have h : Matrix.scalar (Fin n) c ∈ Y ⊓ scalM F :=
      AddSubgroup.mem_inf.2 ⟨hc, (mem_scalM F).2 ⟨hYM _ hc, c, rfl⟩⟩
    rw [hYP, AddSubgroup.mem_bot] at h
    exact scalar_inj hn (h.trans (map_zero _).symm)
  have hYspan : ∀ m ∈ adjM F, trace m = 0 → ∃ c, m - Matrix.scalar (Fin n) c ∈ Y := by
    intro m hm hmt
    have : m ∈ Y ⊔ scalM F := hYP' ▸ (mem_adjM0 F).2 ⟨hm, hmt⟩
    obtain ⟨y, hy, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 this
    obtain ⟨-, c, rfl⟩ := (mem_scalM F).1 hs
    exact ⟨c, by rw [add_sub_cancel_right]; exact hy⟩
  rcases hF with rfl | ⟨σ, H, rfl⟩
  · obtain ⟨z₁, hz₁Y, hz₁t⟩ := exists_dual_scalar hdiv hn Y (fun c y hy => hsm c trivial y hy)
      hY0 hYsc (fun m hmt => hYspan m (AddSubgroup.mem_top _) hmt)
    exact ⟨z₁, AddSubgroup.mem_top _, hz₁Y, by rw [hz₁t]; exact one_ne_zero⟩
  · obtain ⟨hσ, hσσ, hH, hdet⟩ := id hV
    set adj := formAdjHom (σ : K →+* K) H
    have hadj : ∀ X, X ∈ adjM (.unitary σ H) ↔ adj X = X := fun X => by
      rw [adjM, mem_fixedOf]; rfl
    obtain ⟨z, hz, hzY, hzt⟩ := exists_dual_herm2 hdiv hn σ hσσ (halfElt σ)
      (P6bC2Adj.halfElt_spec σ hσ hσσ) adj
      (formAdjHom_smul _ H) (formAdjHom_inv _ hσσ H hdet 1 (one_mul 1) (by rw [one_smul]; exact hH))
      (formAdjHom_mul _ H hdet) (formAdjHom_trace _ H hdet) (formAdjHom_scalar _ H hdet) Y
      (fun y hy => (hadj y).1 (hYM y hy)) hY0 (fun c hc y hy => hsm c hc y hy) hYsc
      (fun m hm hmt => hYspan m ((hadj m).2 hm) hmt)
    exact ⟨z, (hadj z).2 hz, hzY, by rw [hzt]; exact one_ne_zero⟩

/-- **Steps 2–4 of the bottom extension** (as `P6bOddImg.bottom_contra`, with `hperf`). -/
theorem bottom_contra2 [Fintype K] [CharP K 2] (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hGT : Cited.IsAbsIrredSubquot (Cited.clPairRep 2 F 0 false 0 true) Cited.traceZeroSub
      (Cited.traceZeroSub ⊓ Cited.scalarLine))
    (hperf : ⁅(⊤ : Subgroup F.derived), (⊤ : Subgroup F.derived)⁆ = ⊤) (hdiv : 2 ∣ n)
    {Y : AddSubgroup (Matrix (Fin n) (Fin n) K)} (hY : IsInv (conjRep F) Y)
    (hYP' : Y ⊔ scalM F = adjM0 F) {z : Matrix (Fin n) (Fin n) K} (hz : z ∈ adjM F)
    (hzY : ∀ y ∈ Y, trace (z * y) = 0) (hzt : trace z ≠ 0) : False := by
  have hn : 0 < n := by have := hS.1; omega
  have hle := scalM_le_adjM0 (p := 2) F hdiv
  have hP : adjM0 F ⊓ scalM F = scalM F := inf_eq_right.2 hle
  obtain ⟨-, -, hsimp⟩ := adjM0_simple2 F hV hS hF hGT
  rw [hP] at hsimp
  let R : AddSubgroup (Matrix (Fin n) (Fin n) K) :=
    { carrier := {w | w ∈ adjM0 F ∧ ∀ m ∈ adjM0 F, trace (w * m) = 0}
      zero_mem' := ⟨zero_mem _, fun m _ => by simp⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun m hm => by
        rw [Matrix.add_mul, trace_add, ha.2 m hm, hb.2 m hm, add_zero]⟩
      neg_mem' := fun {a} ha => ⟨neg_mem ha.1, fun m hm => by
        rw [Matrix.neg_mul, trace_neg, ha.2 m hm, neg_zero]⟩ }
  have hRinv : IsInv (conjRep F) R := fun g w hw =>
    ⟨isInv_adjM0 F hV g w hw.1, fun m hm => by
      rw [trace_conjRep_mul]; exact hw.2 _ (isInv_adjM0 F hV g⁻¹ m hm)⟩
  have hscalR : scalM F ≤ R := fun x hx => ⟨hle hx, fun m hm => by
    obtain ⟨-, c, rfl⟩ := (mem_scalM F).1 hx
    rw [trace_mul_comm, trace_mul_scalar_of_mem F hm]⟩
  have hR : R = scalM F := by
    rcases hsimp R hscalR (fun w hw => hw.1) hRinv with h | h
    · exact h
    · exfalso
      obtain ⟨v, hv, w, hw, hvw⟩ := exists_trace_pair2 F hV hS hF
      have hvR : v ∈ R := h ▸ hv
      exact hvw (hvR.2 w hw)
  have hmove : ∀ g, ∃ c : K, Matrix.scalar (Fin n) c = conjRep F g z - z := by
    intro g
    have hw : conjRep F g z - z ∈ R := by
      refine ⟨(mem_adjM0 F).2 ⟨sub_mem (conjRep_mem_adjM F hV g hz) hz, by
        rw [trace_sub, trace_conjRep, sub_self]⟩, fun m hm => ?_⟩
      rw [← hYP'] at hm
      obtain ⟨y, hy, s, hs, rfl⟩ := AddSubgroup.mem_sup.1 hm
      rw [Matrix.mul_add, trace_add, Matrix.sub_mul, trace_sub, trace_conjRep_mul,
        hzY _ (hY _ y hy), hzY y hy, sub_self, zero_add]
      obtain ⟨-, c, rfl⟩ := (mem_scalM F).1 hs
      have hw0 : conjRep F g z - z ∈ adjM0 F := (mem_adjM0 F).2 ⟨sub_mem
        (conjRep_mem_adjM F hV g hz) hz, by rw [trace_sub, trace_conjRep, sub_self]⟩
      exact trace_mul_scalar_of_mem F hw0 c
    rw [hR] at hw
    exact ((mem_scalM F).1 hw).2
  choose lam hlam using hmove
  have hlam_mul : ∀ g h, lam (g * h) = lam g + lam h := by
    intro g h
    have e1 : conjRep F h z = z + Matrix.scalar (Fin n) (lam h) := by rw [hlam]; abel
    have e2 : conjRep F g z = z + Matrix.scalar (Fin n) (lam g) := by rw [hlam]; abel
    refine scalar_inj hn ?_
    rw [hlam, map_mul, mul_apply_eq_comp, e1, map_add, conjRep_scalar, e2, map_add]
    abel
  have hlam_one : lam 1 = 0 := by
    refine scalar_inj hn ?_
    rw [hlam, map_one, one_apply_eq_self, sub_self, map_zero]
  let φ : F.derived →* Multiplicative K :=
    { toFun := fun g => Multiplicative.ofAdd (lam g)
      map_one' := by simp [hlam_one]
      map_mul' := fun g h => by simp [hlam_mul] }
  have hfix : ∀ g, conjRep F g z = z := by
    intro g
    have hg : g ∈ commutator F.derived := by
      show g ∈ ⁅(⊤ : Subgroup F.derived), ⊤⁆
      rw [hperf]
      trivial
    have h0 : lam g = 0 := by
      have := Group.Abelianization.commutator_le_ker φ hg
      rw [MonoidHom.mem_ker] at this
      simpa [φ] using this
    have := hlam g
    rw [h0, map_zero] at this
    exact (sub_eq_zero.1 this.symm)
  obtain ⟨c, hc⟩ := derived_centralizer F hV hS (commute_of_conjRep_eq F hfix)
  apply hzt
  rw [hc, show c • (1 : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) c by
    rw [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]]
  exact trace_scalar_of_dvd hdiv c

/-- **`n` even: the bottom extension `K_i I < M₀` is nonsplit** (`family:binary-adjoint`). -/
theorem chain_bottom_nonsplit2 [Fintype K] [CharP K 2] (F : ClForm K n) (hV : F.Valid)
    (hS : F.Stable) (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H)
    (hGT : Cited.IsAbsIrredSubquot (Cited.clPairRep 2 F 0 false 0 true) Cited.traceZeroSub
      (Cited.traceZeroSub ⊓ Cited.scalarLine))
    (hperf : ⁅(⊤ : Subgroup F.derived), (⊤ : Subgroup F.derived)⁆ = ⊤) (hdiv : 2 ∣ n) :
    ¬SplitsAdd (conjRep F) (adjM0 F) (scalM F) := by
  rintro ⟨Y, hY, hYN, hYP, hYP'⟩
  obtain ⟨z, hz, hzY, hzt⟩ := exists_dual_elt2 F hV hS hF hGT hdiv hY hYN hYP hYP'
  exact bottom_contra2 F hV hS hF hGT hperf hdiv hY hYP' hz hzY hzt

/-! ## The cardinality -/

omit [Field K] in
/-- **Fixed points of a semilinear involution, characteristic `2`**: if `adj` is a
`σ`-semilinear additive involution of a `K`-vector space `A`, `2 = 0` in `K` and
`θ + σ θ = 1`, then `|A| = |Fix(adj)|²` (`x = (σθ x + θ x*) + θ (x + x*)`). -/
theorem card_fixed_sq2 {K : Type*} [Field K] {A : Type*} [AddCommGroup A] [Module K A]
    (σ : K ≃+* K) (hσσ : ∀ c, σ (σ c) = c) (θ : K) (hθ : θ + σ θ = 1) (h2 : (2 : K) = 0)
    (adj : A →+ A) (hadj_smul : ∀ (c : K) x, adj (c • x) = σ c • adj x)
    (hinv : ∀ x, adj (adj x) = x) :
    Nat.card {x : A // adj x = x} ^ 2 = Nat.card A := by
  have h2A : ∀ x : A, x + x = 0 := fun x => by rw [← two_smul K x, h2, zero_smul]
  rw [sq, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun p => p.1.1 + θ • p.2.1
      invFun := fun x => (⟨σ θ • x + θ • adj x, by
          rw [map_add, hadj_smul, hadj_smul, hinv, hσσ, add_comm]⟩,
        ⟨x + adj x, by rw [map_add, hinv, add_comm]⟩)
      left_inv := fun p => ?_
      right_inv := fun x => ?_ }
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    simp only [map_add, hadj_smul, ha, hb, Prod.mk.injEq, Subtype.mk.injEq]
    constructor
    · have e : σ θ • (a + θ • b) + θ • (a + σ θ • b) = (σ θ + θ) • a + (θ * σ θ) • (b + b) := by
        module
      rw [e, h2A, smul_zero, add_zero, add_comm, hθ, one_smul]
    · have e : a + θ • b + (a + σ θ • b) = (a + a) + (θ + σ θ) • b := by module
      rw [e, h2A, zero_add, hθ, one_smul]
  · simp only
    have e : σ θ • x + θ • adj x + θ • (x + adj x) = (θ + σ θ) • x + θ • (adj x + adj x) := by
      module
    rw [e, h2A, smul_zero, add_zero, hθ, one_smul]

/-- `M ≃ M₀ × K_i` via the trace, using an element `e₀ ∈ M` of trace `1`. -/
theorem card_adjM_eq2 (F : ClForm K n) (hV : F.Valid) (hn : 0 < n)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H) :
    Nat.card (adjM F) = Nat.card (adjM0 F) * Nat.card (defField F) := by
  obtain ⟨e, he, het⟩ := exists_trace_ne_zero2 F hV hn hF
  have hte : trace e ∈ defField F := trace_mem_defField F hV he
  set e₀ := (trace e)⁻¹ • e
  have he₀ : e₀ ∈ adjM F := smul_mem_adjM F (inv_mem_defField F hte) he
  have he₀t : trace e₀ = 1 := by rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ het]
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x => (⟨x.1 - trace x.1 • e₀, (mem_adjM0 F).2 ⟨sub_mem x.2
          (smul_mem_adjM F (trace_mem_defField F hV x.2) he₀), by
          rw [trace_sub, trace_smul, he₀t, smul_eq_mul, mul_one, sub_self]⟩⟩,
        ⟨trace x.1, trace_mem_defField F hV x.2⟩)
      invFun := fun y => ⟨y.1.1 + y.2.1 • e₀, add_mem ((mem_adjM0 F).1 y.1.2).1
        (smul_mem_adjM F y.2.2 he₀)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => ?_ }
  have ht : trace (y.1.1 + y.2.1 • e₀) = y.2.1 := by
    rw [trace_add, ((mem_adjM0 F).1 y.1.2).2, trace_smul, he₀t, smul_eq_mul, mul_one, zero_add]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ht)
  simp only [ht, add_sub_cancel_right]

/-- `|M| = |K_i|^{n²}` for `SL` and `SU` in characteristic `2`. -/
theorem card_adjM_pow2 [Fintype K] [CharP K 2] (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H) :
    Nat.card (adjM F) = Nat.card (defField F) ^ (adjDimH F + 2) := by
  have hn := hS.1
  rcases hF with rfl | ⟨σ, H, rfl⟩
  · rw [show adjM (.linear : ClForm K n) = ⊤ from rfl, AddSubgroup.card_top,
      show defField (.linear : ClForm K n) = Set.univ from rfl, Nat.card_univ, card_mat, adjDimH]
    congr 1
    have : 2 ≤ n * n := by nlinarith
    rw [sq]; omega
  · obtain ⟨hσ, hσσ, hH, hdet⟩ := id hV
    have hθ := P6bC2Adj.halfElt_spec σ hσ hσσ
    set adj := formAdjHom (σ : K →+* K) H
    have hinv : ∀ X, adj (adj X) = X :=
      formAdjHom_inv _ hσσ H hdet 1 (one_mul 1) (by rw [one_smul]; exact hH)
    have hM := card_fixed_sq2 σ hσσ _ hθ CharTwo.two_eq_zero adj (formAdjHom_smul _ H) hinv
    have hK := card_fixed_sq2 (A := K) σ hσσ _ hθ CharTwo.two_eq_zero σ.toAddMonoidHom
      (fun c x => by simp [smul_eq_mul]) hσσ
    have e1 : Nat.card (adjM (.unitary σ H)) = Nat.card {X // adj X = X} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun X => by rw [adjM, mem_fixedOf]; rfl)
    have e2 : Nat.card (defField (.unitary σ H)) = Nat.card {c : K // σ.toAddMonoidHom c = c} :=
      rfl
    rw [e1, e2, adjDimH]
    rw [card_mat, ← hK, ← pow_mul] at hM
    have hexp : n ^ 2 - 2 + 2 = n * n := by
      have : 2 ≤ n * n := by nlinarith
      rw [sq]; omega
    rw [hexp]
    refine Nat.pow_left_injective two_ne_zero ?_
    simp only
    rw [hM, ← pow_mul, mul_comm]

/-- **`|M₀| = |K_i I|^{dim H + 1}`** (`family:binary-adjoint`). -/
theorem chain_card2 [Fintype K] [CharP K 2] (F : ClForm K n) (hV : F.Valid) (hS : F.Stable)
    (hF : F = .linear ∨ ∃ σ H, F = .unitary σ H) :
    Nat.card (adjM0 F) = Nat.card (scalM F) ^ (adjDimH F + 1) := by
  have hn : 0 < n := by have := hS.1; omega
  have h1 := card_adjM_eq2 F hV hn hF
  rw [card_adjM_pow2 F hV hS hF, pow_succ] at h1
  rw [card_scalM F hV hn]
  have : Nonempty (defField F) := ⟨⟨1, one_mem_defField F⟩⟩
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h1).symm

end GroupIso.W4AdjR
