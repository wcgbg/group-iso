import GroupIso.ThreeTensor.TTI2.Deep.W17Paired.Values

/-!
# Projected contractions: the mixed general-linear pattern

The mixed general-linear version of `tensor:projected-pairing-contractions` (`tensor:G7-proof`,
for `(tensor:g7-gl-pairing)`, `tensor:pairing-coordinate-formulas`):

> For `(tensor:g7-gl-pairing)`, put `𝓜_{j,T}(x) y = B_j(x, y)`. A mark is `(x, φ)` with `x ≠ 0`,
> `φ ∈ Hom_𝔽(A, 𝔽)` and `φ(x) = 1`. Use `P_{x,φ} = I - x ⊗ φ`,
> `D_{j,T,(x,φ)} = P_{x,φ} 𝓜_{j,T}(x) P_{x,φ}`. [...] The added pairing term changes this operator
> by `α_j(x) P_{x,φ}`: the term `β_j(P_{x,φ} y) x` is killed by the left projection. The
> compression error, same-point difference and additive defect have ranks at most `2f`, `4f` and
> `6f`, respectively. Thus the preceding construction and proofs apply with these smaller bounds.
> Apply the construction also to `B_j(y, x)` to extract `β_j`.

* `GLMark`, `glPt`, `glProj`: the marks `(x, φ)`, their base points and projections `I - x ⊗ φ`;
* `glProj_idem`, `glProj_ker`: `P` is idempotent with kernel `𝔽 x` (`F_p`-dimension at most
  `f`), so the compression error has rank at most `2f`;
* `gl_projected_shift`: the added pairing term `α_j(x) y + β_j(y) x` changes `D_{j,T,v}` by
  `α_j(x) P_v`; `gl_algebras_eq`: the algebras are unchanged;
* `gl_values`, `gl_value_shift`: the field-value maps (additive, independent of the marks) and
  their shift by `α_j`, under the field-quotient hypothesis with `N > 6f`.

Not a numbered environment by itself; part of the mathematical core of
`tensor:projected-pairing-contractions` (its mixed general-linear version).
-/

namespace GroupIso.W17Paired

open Module GroupIso.ThreeTensor

variable (p : ℕ) [Fact p.Prime] {𝔽 A : Type*} [Field 𝔽] [Fintype 𝔽] [Algebra (ZMod p) 𝔽]
  [AddCommGroup A] [Module 𝔽 A] [Module (ZMod p) A] [IsScalarTower (ZMod p) 𝔽 A]

variable (𝔽 A) in
/-- **The marks of the mixed general-linear pattern** (`tensor:scalar-pairing-extraction`): pairs `(x, φ)` with
`φ ∈ Hom_𝔽(A, 𝔽)` and `φ(x) = 1` (so `x ≠ 0`). -/
abbrev GLMark : Type _ := {v : A × (A →ₗ[𝔽] 𝔽) // v.2 v.1 = 1}

noncomputable instance [Finite A] : Fintype (GLMark 𝔽 A) := by
  haveI : Finite (A →ₗ[𝔽] 𝔽) := Finite.of_injective _ DFunLike.coe_injective
  exact Fintype.ofFinite _

noncomputable instance : DecidableEq (GLMark 𝔽 A) := Classical.decEq _

/-- The base point `x` of a mark `(x, φ)`. -/
def glPt (v : GLMark 𝔽 A) : A := v.1.1

/-- **The projection `P_{x,φ} = I - x ⊗ φ`** (`tensor:scalar-pairing-extraction`), as an `𝔽`-linear map. -/
def glProjF (v : GLMark 𝔽 A) : A →ₗ[𝔽] A := LinearMap.id - v.1.2.smulRight v.1.1

/-- The projection `P_{x,φ}`, as an `F_p`-linear operator. -/
def glProj (v : GLMark 𝔽 A) : Module.End (ZMod p) A := (glProjF v).restrictScalars (ZMod p)

omit [Fintype 𝔽] in
theorem glProjF_apply (v : GLMark 𝔽 A) (w : A) : glProjF v w = w - v.1.2 w • v.1.1 := rfl

omit [Fintype 𝔽] in
/-- `P_{x,φ} x = 0`. -/
theorem glProjF_pt (v : GLMark 𝔽 A) : glProjF v v.1.1 = 0 := by
  rw [glProjF_apply, v.2, one_smul, sub_self]

omit [Fintype 𝔽] in
theorem glProj_idem (v : GLMark 𝔽 A) : glProj p v ∘ₗ glProj p v = glProj p v := by
  refine LinearMap.ext fun w => ?_
  change glProjF v (glProjF v w) = glProjF v w
  rw [glProjF_apply (w := glProjF v w), glProjF_apply v w, map_sub, map_smul, v.2, smul_eq_mul,
    mul_one, sub_self, zero_smul, sub_zero]

/-- **The kernel of `P_{x,φ}` is in `𝔽 x`**, of `F_p`-dimension at most `f`. -/
theorem glProj_ker (v : GLMark 𝔽 A) :
    finrank (ZMod p) (LinearMap.ker (glProj p v)) ≤ finrank (ZMod p) 𝔽 := by
  have : Module.Finite (ZMod p) 𝔽 := Module.Finite.of_finite
  let g : 𝔽 →ₗ[ZMod p] A :=
    { toFun := fun t => t • v.1.1
      map_add' := fun s t => add_smul s t _
      map_smul' := fun c s => by simp only [smul_assoc, RingHom.id_apply] }
  have hle : LinearMap.ker (glProj p v) ≤ LinearMap.range g := by
    intro w hw
    have : w - v.1.2 w • v.1.1 = 0 := hw
    exact ⟨v.1.2 w, (sub_eq_zero.1 this).symm⟩
  exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le g)

omit [Fintype 𝔽] in
/-- **The shift by the mixed general-linear pairing term** (`tensor:scalar-pairing-extraction`): if
`B'_j(x, y) = B_j(x, y) + α_j(x) y + β_j(y) x`, then `D_{j,T',v} = D_{j,T,v} + α_j(x) P_v`, since
`P_v x = 0` kills `β_j(P_v y) x`. -/
theorem gl_projected_shift {J : Type*} (M M' : J → A →ₗ[ZMod p] Module.End (ZMod p) A)
    (α β : J → A → 𝔽) (hM' : ∀ j x y, M' j x y = M j x y + α j x • y + β j y • x)
    (j : J) (v : GLMark 𝔽 A) :
    cD p glPt (glProj p) M' j v =
      cD p glPt (glProj p) M j v + scalarOp p (α j (glPt v)) ∘ₗ glProj p v := by
  refine LinearMap.ext fun y => ?_
  simp only [cD, LinearMap.add_apply, LinearMap.comp_apply, hM', scalarOp, glProj,
    LinearMap.coe_restrictScalars, LinearMap.lsmul_apply, map_add, map_smul, glPt]
  rw [glProjF_pt, smul_zero, add_zero]
  congr 1
  rw [show glProjF v (glProjF v y) = glProjF v y from LinearMap.congr_fun (glProj_idem p v) y]

omit [Fintype 𝔽] in
/-- **The algebras are unchanged by the pairing translation** (`tensor:scalar-pairing-extraction`). -/
theorem gl_algebras_eq {J : Type*} (M M' : J → A →ₗ[ZMod p] Module.End (ZMod p) A)
    (α β : J → A → 𝔽) (hM' : ∀ j x y, M' j x y = M j x y + α j x • y + β j y • x)
    (I : Finset (GLMark 𝔽 A)) :
    markAlg (𝔽 := 𝔽) p (markOps p (glProj p) (cD p glPt (glProj p) M')) I =
      markAlg (𝔽 := 𝔽) p (markOps p (glProj p) (cD p glPt (glProj p) M)) I :=
  markAlg_shift_eq p (glProj p) _ _ (fun j v => α j (glPt v))
    (gl_projected_shift p M M' α β hM') I

omit [Fintype 𝔽] in
/-- Every nonzero vector has a mark. -/
theorem exists_glMark [FiniteDimensional 𝔽 A] {x : A} (hx : x ≠ 0) :
    ∃ v : GLMark 𝔽 A, glPt v = x := by
  obtain ⟨φ, hφ⟩ : ∃ φ : A →ₗ[𝔽] 𝔽, φ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hx ((Module.forall_dual_apply_eq_zero_iff 𝔽 x).1 h)
  exact ⟨⟨(x, (φ x)⁻¹ • φ), by simp [inv_mul_cancel₀ hφ]⟩, rfl⟩

variable [Module.Finite (ZMod p) A] [FiniteDimensional 𝔽 A] [Finite A]

/-- **The field-value maps of the mixed general-linear pattern** (`tensor:scalar-pairing-extraction`): with
compatible field quotients whose annihilators have dimension `N > 6f`, the quotient values of the
compressed operators are the values at the base points of additive maps `λ_j : A → 𝕂`. -/
theorem gl_values {J : Type*} {M : J → A →ₗ[ZMod p] Module.End (ZMod p) A} {N : ℕ}
    (hN : 6 * finrank (ZMod p) 𝔽 < N)
    (Q : QuotData (𝔽 := 𝔽) p (markOps p (glProj p) (cD p glPt (glProj p) M)) Finset.univ N) :
    ∃ lam : J → A →+ Q.K, ∀ j (v : GLMark 𝔽 A), val Q j v (Finset.mem_univ v) = lam j (glPt v) :=
  (projected_pairing_values Q (glProj_idem p) (glProj_ker p) hN fun x hx => by
    obtain ⟨v, hv⟩ := exists_glMark (𝔽 := 𝔽) hx
    exact ⟨v, Finset.mem_univ _, hv⟩).imp fun _ h j v => h j v (Finset.mem_univ v)

omit [FiniteDimensional 𝔽 A] in
/-- **The shift of the field values in the mixed general-linear pattern** (`tensor:scalar-pairing-extraction`):
with the same quotients, the value of `D_{j,T',v}` is `λ_{T,j}(x) + α_j(x)`. -/
theorem gl_value_shift {J : Type*} {M M' : J → A →ₗ[ZMod p] Module.End (ZMod p) A}
    {α β : J → A → 𝔽} (hM' : ∀ j x y, M' j x y = M j x y + α j x • y + β j y • x)
    {N : ℕ} (hN : 6 * finrank (ZMod p) 𝔽 < N)
    (Q : QuotData (𝔽 := 𝔽) p (markOps p (glProj p) (cD p glPt (glProj p) M)) Finset.univ N)
    (j : J) (v : GLMark 𝔽 A) :
    Q.img {v} (Finset.subset_univ _) (card_singleton_le v) (cD p glPt (glProj p) M' j v)
        (cD_shift_mem (gl_projected_shift p M M' α β hM') (Finset.mem_singleton_self v) j) =
      val Q j v (Finset.mem_univ v) + iota Q (α j (glPt v)) :=
  projected_value_shift Q (glProj_idem p) (glProj_ker p) (by omega)
    (gl_projected_shift p M M' α β hM') j (Finset.mem_univ v)

end GroupIso.W17Paired
