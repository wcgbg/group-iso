import GroupIso.Classical.Alg.Cogen.W18.DegOne

/-!
# Maps from the dual of the enveloping algebra to `M/M^D`, in the coordinates of `M`

A helper for `W17Cogen.envCoverK_fqOut_linear` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`. When every component of the shape has length two, the answer
`W17Cogen.fqOut` is `M` itself with the generator matrices of `M`, numerator everything and
denominator the fixed vectors `M^D`. So the condition `W18Cogen.EnvCoverK I (fqOut I)` says that
there are finitely many additive maps `π_k : D(A_ρ) → M`, equivariant modulo `M^D`, whose common
kernel modulo `M^D` is the span of the type images and which send every type image into `M^D`.
This file states that condition in the coordinates of `M` (`EnvCovM`, with the action `repM` of
every `g ∈ D` instead of the listed generator matrices) and proves the equivalence
(`envCoverK_fqOut_iff`).

* `fixM`: the fixed vectors `M^D`.
* `EnvCovM`: the condition in the coordinates of `M`.
* `envCoverK_fqOut_iff`: the equivalence, for shapes with components of length two.

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen
  GroupIso.W17Cogen GroupIso.W11Cogen GroupIso.Classical.W5Cogen GroupIso.GroupIsoSec.ModAlg
  GroupIso.GroupIsoSec.CohomAlg2 Matrix

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- **The fixed vectors `M^D`** of the module `M` of the shape. -/
def fixM : AddSubgroup (Fin I.D → ZMod I.p) where
  carrier := {v | ∀ g, I.repM g v = v}
  zero_mem' := fun g => map_zero _
  add_mem' := fun {a b} ha hb g => by
    show I.repM g (a + b) = a + b
    rw [map_add, ha g, hb g]
  neg_mem' := fun {a} ha g => by
    show I.repM g (-a) = -a
    rw [map_neg, ha g]

theorem mem_fixM {v : Fin I.D → ZMod I.p} : v ∈ fixM I ↔ ∀ g, I.repM g v = v := Iff.rfl

theorem repM_mem_fixM (g : I.grp) {v : Fin I.D → ZMod I.p} (hv : v ∈ fixM I) :
    I.repM g v ∈ fixM I := by
  rw [hv g]; exact hv

/-- **Maps from `D(A_ρ)` to `M/M^D` with kernel the span of the type images** (`family:representation-reduction`), in the coordinates of `M`: finitely many additive maps
`π_k : D(A_ρ) → M`, equivariant modulo the fixed vectors, whose common kernel modulo the fixed
vectors lies in the span of the images of the trivial line, the natural modules and their duals,
and which send each of these images into the fixed vectors. -/
def EnvCovM : Prop :=
  ∃ (s : ℕ) (π : Fin s → DualA I →+ (Fin I.D → ZMod I.p)),
    (∀ k g w, π k (σA I g w) - I.repM g (π k w) ∈ fixM I) ∧
    (∀ w, (∀ k, π k w ∈ fixM I) → w ∈ AddSubgroup.closure (typeImgs I (σA I))) ∧
    ∀ k, ∀ w ∈ typeImgs I (σA I), π k w ∈ fixM I

/-- The body of `W18Cogen.EnvCoverK`, for a presented module `Q`. -/
def EnvK (Q : QuotPres) : Prop :=
  ∃ (s : ℕ) (π : Fin s → DualA I →+ (Fin Q.dim → ZMod I.p)),
    (∀ k w, π k w ∈ I.numOf Q) ∧
    (∀ k, ∀ j < I.gens.length, ∀ g : I.grp, (∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) :
        Matrix _ _ (ZMod I.p)) =
          decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) →
      ∀ w, π k (σA I g w) - decMat (decFp I.p) Q.dim Q.dim (Q.act.getD j []) *ᵥ
        π k w ∈ I.denOf Q) ∧
    (∀ w, (∀ k, π k w ∈ I.denOf Q) → w ∈ AddSubgroup.closure (typeImgs I (σA I))) ∧
    ∀ k, ∀ w ∈ typeImgs I (σA I), π k w ∈ I.denOf Q

theorem envCoverK_eq (o : ReprRedOut) : W18Cogen.EnvCoverK I o = EnvK I o.modI := rfl

omit [Fact I.p.Prime] in
/-- The module of `fqOut` when every component has length two. -/
theorem fqOut_modI (hsh : I.shape.filter deg2B = I.shape) :
    (fqOut I).modI = ⟨shDimL I.dims (shapeT I.shape),
      genMatsL I.p (shDimL I.dims (shapeT I.shape)) I.dims I.gens (shapeT I.shape),
      idMatL (shDimL I.dims (shapeT I.shape)),
      fixL I.p (shDimL I.dims (shapeT I.shape))
        (genMatsL I.p (shDimL I.dims (shapeT I.shape)) I.dims I.gens (shapeT I.shape))⟩ := by
  unfold fqOut
  rw [hsh]
  rfl

/-- Compatibility with the listed generators modulo `M^D` gives compatibility with every element
of `D`. -/
theorem equiv_of_gens (π : DualA I →+ (Fin I.D → ZMod I.p))
    (h : ∀ j < I.gens.length, ∀ g : I.grp, (∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) :
        Matrix _ _ (ZMod I.p)) =
          decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) →
      ∀ w, π (σA I g w) - I.repM g (π w) ∈ fixM I) :
    ∀ g w, π (σA I g w) - I.repM g (π w) ∈ fixM I := by
  refine GroupIso.W7Cogen.grp_induction I
    (P := fun g => ∀ w, π (σA I g w) - I.repM g (π w) ∈ fixM I) ?_ ?_ ?_ ?_
  · intro w
    rw [map_one, map_one]
    simp only [one_apply_eq_self, sub_self]
    exact zero_mem _
  · intro g h hg hh w
    have e : π (σA I (g * h) w) - I.repM (g * h) (π w) =
        (π (σA I g (σA I h w)) - I.repM g (π (σA I h w))) +
          I.repM g (π (σA I h w) - I.repM h (π w)) := by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, map_sub]
      abel
    rw [e]
    exact add_mem (hg _) (repM_mem_fixM I g (hh w))
  · intro g hg w
    have e : π (σA I g⁻¹ w) - I.repM g⁻¹ (π w) =
        -I.repM g⁻¹ (π (σA I g (σA I g⁻¹ w)) - I.repM g (π (σA I g⁻¹ w))) := by
      rw [← mul_apply_eq_comp (σA I g), ← map_mul, mul_inv_cancel, map_one,
        one_apply_eq_self, map_sub, ← mul_apply_eq_comp (I.repM g⁻¹), ← map_mul,
        inv_mul_cancel, map_one, one_apply_eq_self]
      abel
    rw [e]
    exact neg_mem (repM_mem_fixM I _ (hg _))
  · rintro g ⟨j, hj, hgj⟩
    exact h j hj g hgj

/-- **The two forms of the condition agree** when every component has length two. -/
theorem envCoverK_fqOut_iff (hI : I.Valid) (hsh : I.shape.filter deg2B = I.shape) :
    W18Cogen.EnvCoverK I (fqOut I) ↔ EnvCovM I := by
  rw [envCoverK_eq, fqOut_modI I hsh]
  suffices key : ∀ N (hN : N = I.D), EnvK I ⟨N, genMatsL I.p N I.dims I.gens (shapeT I.shape),
      idMatL N, fixL I.p N (genMatsL I.p N I.dims I.gens (shapeT I.shape))⟩ ↔ EnvCovM I from
    key _ (shDimL_eq I hI)
  rintro N rfl
  set Q : QuotPres := ⟨I.D, genMatsL I.p I.D I.dims I.gens (shapeT I.shape), idMatL I.D,
    fixL I.p I.D (genMatsL I.p I.D I.dims I.gens (shapeT I.shape))⟩ with hQ
  have hlen : Q.act.length = I.gens.length := by simp [hQ, genMatsL]
  have hnum : I.numOf Q = ⊤ := by
    rw [ReprRedInst.numOf]
    change (spanVecs (decFp I.p) I.D (idMatL I.D)).toAddSubgroup = ⊤
    rw [spanVecs_idMatL I]
    rfl
  -- the generator matrices
  have hgen : ∀ j < I.gens.length, ∀ g : I.grp, (∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) :
      Matrix _ _ (ZMod I.p)) = decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) →
      ∀ v, decMat (decFp I.p) Q.dim Q.dim (Q.act.getD j []) *ᵥ v = I.repM g v := by
    intro j hj g hg v
    change decMat (decFp I.p) I.D I.D ((genMatsL I.p I.D I.dims I.gens (shapeT I.shape)).getD j [])
      *ᵥ v = _
    rw [decMat_genMatsL I hI hj, repM_gen I hg]
  -- the denominator is `M^D`
  have hden : ∀ v, v ∈ I.denOf Q ↔ v ∈ fixM I := by
    intro v
    change v ∈ spanVecs (decFp I.p) Q.dim (fixL I.p Q.dim Q.act) ↔ _
    rw [mem_fixL_iff, hlen]
    constructor
    · intro h
      refine GroupIso.W7Cogen.grp_induction I (P := fun g => I.repM g v = v) ?_ ?_ ?_ ?_
      · rw [map_one]; rfl
      · intro g h hg hh
        rw [map_mul, mul_apply_eq_comp, hh, hg]
      · intro g hg
        have e : I.repM g⁻¹ (I.repM g v) = v := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
        rwa [hg] at e
      · rintro g ⟨j, hj, hgj⟩
        rw [← hgen j hj g hgj]
        exact h j hj
    · intro h j hj
      obtain ⟨g, hg⟩ := GroupIso.W7Cogen.exists_gen I hI hj
      rw [hgen j hj g hg]
      exact h g
  constructor
  · rintro ⟨s, π, -, h2, h3, h4⟩
    refine ⟨s, π, fun k => equiv_of_gens I (π k) fun j hj g hg w => ?_, fun w hw => h3 w
      fun k => (hden _).2 (hw k), fun k w hw => (hden _).1 (h4 k w hw)⟩
    have := h2 k j hj g hg w
    rwa [hgen j hj g hg, hden] at this
  · rintro ⟨s, π, h1, h2, h3⟩
    refine ⟨s, π, fun k w => by rw [hnum]; trivial, fun k j hj g hg w => ?_, fun w hw => h2 w
      fun k => (hden _).1 (hw k), fun k w hw => (hden _).2 (h3 k w hw)⟩
    rw [hgen j hj g hg, hden]
    exact h1 k g w

end GroupIso.W20CogenSL
