import GroupIso.ThreeTensor.Alg3.W20Ax.OGamIns

/-!
# The layer `ω₁ + ω₂` of `Γ³V` of the orthogonal cube in characteristic three

In the standard orthogonal coordinates (`GroupIso.W15Ax`, `3 = 0`, at least nine hyperbolic
classes): the symmetrized insertion `insG` of `V` into the invariant tensors with zero diagonal
`GamP` is equivariant for the isometries and injective; `KG = GamP ⊓ ker c₁₂` and
`AG = KG ⊓ im insG` are invariant; and `gamO_simple`: an `Ω`-invariant `Y` with `AG ≤ Y ≤ KG` is
`AG` or `KG`. So `GamP` has the contraction `c₁₂` onto `V`, the insertion of `V` and the simple
layer `KG / AG`, the type `ω₁ + ω₂` of `(*)` (`cubic:highest-weight-setup`), the only type outside degree
two of `Γ³V` (`cubic:ternary-pure-powers`: "In `Γ³V`, the multiplicities at `b, c` are both one. The
weight `b` forces `ω₁+ω₂`; its one-dimensional Levi middle weight exhausts weight `c`. Thus
`Γ³V` has exactly that type outside the quadratic list"), for the orthogonal groups. The proof uses
root elements of `Ω` only (`conc6`, `genG`, `ins_caseG`). All proved.
-/

namespace GroupIso.W20Ax

open GroupIso.W14Ax GroupIso.W15Ax GroupIso.W18Ax Matrix

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

/-- The insertion part of the contraction kernel. -/
noncomputable def AG (d : Fin k → K) : Submodule K (I3 (OL m k) → K) :=
  KG d ⊓ LinearMap.range (insG d : (OL m k → K) →ₗ[K] _)

theorem insG_kr (hd : ∀ z, d z ≠ 0) {g : Matrix (OL m k) (OL m k) K} (hg : IsO d g)
    (v : OL m k → K) : insG d (g *ᵥ v) = kr g g g *ᵥ insG d v := by
  simp only [insG, LinearMap.add_apply, ins12_kr hd hg, ins13_kr hd hg, ins23_kr hd hg,
    Matrix.mulVec_add]

theorem insG_mem (h3 : (3 : K) = 0) (v : OL m k → K) :
    insG d v ∈ (GamP : Submodule K (I3 (OL m k) → K)) := by
  refine ⟨mem_Gam.2 ⟨fun i j l => insG_23 v i j l, fun i j l => ?_⟩, mem_ker_diagL.2 fun i => ?_⟩
  · rw [← insG_12, insG_23, insG_12]
  · rw [insG_apply]; linear_combination (Hm d i i * v i) * h3

theorem insG_inj (hm : 2 ≤ m) : Function.Injective (insG d : (OL m k → K) →ₗ[K] _) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  funext x
  obtain ⟨j, hj⟩ := exists_cls_ne hm x
  have := congrFun hv (.inl (j, false), .inl (j, true), x)
  rw [insG_apply, Pi.zero_apply, Hm_ll, Hm_ne (x := .inl (j, false)) (y := x) (hj true),
    Hm_ne (x := .inl (j, true)) (y := x) (hj false)] at this
  simpa [pt] using this

theorem kG_pres {g : Matrix (OL m k) (OL m k) K} (h3 : (3 : K) = 0) (hg : IsO d g) :
    ∀ f ∈ (KG d : Submodule K (I3 (OL m k) → K)), kr g g g *ᵥ f ∈ KG d := by
  rintro f ⟨hf, hc⟩
  refine ⟨allInvL_GamP h3 g f hf, ?_⟩
  change W15Ax.c12 d (kr g g g *ᵥ f) = 0
  rw [c12_kr hg, show W15Ax.c12 d f = 0 from hc, Matrix.mulVec_zero]

theorem aG_pres (hd : ∀ z, d z ≠ 0) {g : Matrix (OL m k) (OL m k) K} (h3 : (3 : K) = 0)
    (hg : IsO d g) :
    ∀ f ∈ (AG d : Submodule K (I3 (OL m k) → K)), kr g g g *ᵥ f ∈ AG d := by
  rintro f ⟨hf, ⟨v, rfl⟩⟩
  exact ⟨kG_pres h3 hg _ hf, ⟨g *ᵥ v, insG_kr hd hg v⟩⟩

/-- **The layer `KG / AG` is simple** (`3 = 0`, nine hyperbolic classes). -/
theorem gamO_simple (hd : ∀ z, d z ≠ 0) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y)
    (h3 : (3 : K) = 0) (hm : 9 ≤ m) (hAY : AG d ≤ Y) (hYK : Y ≤ KG d) : Y = AG d ∨ Y = KG d := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of3 h3
  by_cases hex : ∃ y ∈ Y, ∃ a b c : Lt m, a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 ∧
      y (.inl a, .inl b, .inl c) ≠ 0
  · right
    obtain ⟨y, hy, a, b, c, hab, hac, hbc, hv⟩ := hex
    obtain ⟨e₁, e₂, e₃, h₁₂, h₁₃, h₂₃, h, hh, v₁, v₂, v₃, hval⟩ :=
      conc6 hd hY h2 hm hy hab hac hbc
    have he := sym_eq_of_support (nL h₁₂) (nL h₁₃) (nL h₂₃) (hYK hh).1.1 v₁ v₂ v₃
    rw [hval] at he
    have hT : sT (.inl e₁) (.inl e₂) (.inl e₃) ∈ Y := mem_of_smul_mem' hv (he ▸ hh)
    exact le_antisymm hYK (genG hd hY h2 hm hYK h₁₂ h₁₃ h₂₃ hT)
  have hz : ∀ y ∈ Y, ∀ a b c : Lt m, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 →
      y (.inl a, .inl b, .inl c) = 0 := by
    intro y hy a b c hab hac hbc
    by_contra h
    exact hex ⟨y, hy, a, b, c, hab, hac, hbc, h⟩
  have hz2 : ∀ y ∈ Y, ∀ a b : Lt m, a.1 ≠ b.1 → y (.inl a, .inl a, .inl b) = 0 := by
    intro y hy a b hab
    obtain ⟨c, -, hc, -, -⟩ := exists_fresh2 hm [a.1, b.1] (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hn := nop_mem (pres_xR hd hY h2 (a := (c, false)) (b := a) (by cls_ne')) hy
    have := hz _ hn (c, false) a b (by cls_ne') (by cls_ne') hab
    rwa [nop_xR_eval1 (by cls_ne') (nL (by cls_ne')) (by simp [ne_pt]) (nL (by cls_ne'))
      (nL (by cls_ne'))] at this
  left
  refine le_antisymm (fun y hy => ⟨hYK hy, ?_⟩) hAY
  exact ins_caseG hd hY h2 hm hYK hz hz2 h3 y hy

end GroupIso.W20Ax
