import GroupIso.Classical.Alg.Cogen.W10.LinSpan

/-!
# The degree-one case of the characteristic-two target model: the dual of the enveloping algebra

A helper for `W9Cogen.twoEnvCover_alg` (`family:representation-reduction`), namespace `GroupIso.W10Cogen`.

The dual `D(A_ρ)` of the enveloping algebra of `M` is a quotient of `M^{dim M}`: every functional
on `A_ρ` extends to `End(M)` and so has the form `a ↦ Σ_b (a y_b)_b`, a sum of the lifts of the
coordinate functionals of `M` (the inverse map of equation `family:dual-right-evaluation`,
`family:cogenerators`). Hence, for a degree-one module, `D(A_ρ)` is a sum of images of `M` and is
spanned by type images.

* `liftB`, `liftB_equivariant`: the lift `y ↦ (a ↦ (a y)_b)`, equivariant.
* `dualA_eq_sum_liftB`: every element of `D(A_ρ)` is `Σ_b liftB b (y_b)`.
* `dualA_mem_closure_of_lin`: for a degree-one module, `D(A_ρ)` lies in the span of the images
  of the trivial line, the natural modules of the factors and their duals.
-/

namespace GroupIso.W10Cogen

open GroupIso.Classical GroupIso.W9Cogen Matrix

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The lift `y ↦ (a ↦ (a y)_b)` of the `b`-th coordinate functional of `M` to `D(A_ρ)`
(the map `dualRightLift` of equation `family:dual-right-evaluation`, `family:cogenerators`). -/
noncomputable def liftB (b : Fin I.D) : (Fin I.D → ZMod I.p) →+ DualA I where
  toFun y := DualReg.ofDual
    { toFun := fun a : envAlg I => ((a : Module.End (ZMod I.p) (Fin I.D → ZMod I.p)) y) b
      map_add' := fun a a' => by simp
      map_smul' := fun c a => by simp }
  map_zero' := DualReg.ext fun a => by simp
  map_add' y y' := DualReg.ext fun a => by simp

theorem liftB_apply (b : Fin I.D) (y : Fin I.D → ZMod I.p) (a : envAlg I) :
    (liftB I b y).toDual a = ((a : Module.End (ZMod I.p) (Fin I.D → ZMod I.p)) y) b := rfl

/-- The lifts are equivariant. -/
theorem liftB_equivariant (b : Fin I.D) (g : I.grp) (y : Fin I.D → ZMod I.p) :
    liftB I b (I.repM g y) = σA I g (liftB I b y) :=
  DualReg.ext fun a => by
    rw [σA_apply, DualReg.smul_apply, liftB_apply, liftB_apply]
    rfl

/-- **`D(A_ρ)` is a quotient of `M^{dim M}`**: every functional on `A_ρ` is
`a ↦ Σ_b (a y_b)_b` for some vectors `y_b ∈ M` (extend it to `End(M)` and read off its
values on the matrix units). -/
theorem dualA_eq_sum_liftB (f : DualA I) :
    ∃ y : Fin I.D → Fin I.D → ZMod I.p, f = ∑ b, liftB I b (y b) := by
  set S := Subalgebra.toSubmodule (envAlg I)
  let f' : S →ₗ[ZMod I.p] ZMod I.p :=
    { toFun := fun x => f.toDual ⟨x.1, (Subalgebra.mem_toSubmodule _).1 x.2⟩
      map_add' := fun x x' => by rw [← map_add]; rfl
      map_smul' := fun c x => by rw [← map_smul]; rfl }
  obtain ⟨G, hG⟩ := LinearMap.exists_extend f'
  refine ⟨fun b c => G (Matrix.toLin' (Matrix.single b c 1)), DualReg.ext fun a => ?_⟩
  have h1 : f.toDual a = G (a : Module.End (ZMod I.p) (Fin I.D → ZMod I.p)) := by
    have := congrArg (fun F => F ⟨(a : Module.End (ZMod I.p) (Fin I.D → ZMod I.p)),
      (Subalgebra.mem_toSubmodule _).2 a.2⟩) hG
    simpa [f'] using this.symm
  rw [h1]
  have h2 : (∑ b, liftB I b (fun c => G (Matrix.toLin' (Matrix.single b c 1)))).toDual a =
      ∑ b, (liftB I b (fun c => G (Matrix.toLin' (Matrix.single b c 1)))).toDual a :=
    LinearMap.sum_apply _ _ _
  rw [h2]
  simp only [liftB_apply]
  set A := LinearMap.toMatrix' (a : Module.End (ZMod I.p) (Fin I.D → ZMod I.p))
  have hA : (a : Module.End (ZMod I.p) (Fin I.D → ZMod I.p)) = Matrix.toLin' A :=
    (Matrix.toLin'_toMatrix' _).symm
  have hs : ∀ b c, Matrix.single b c (A b c) = A b c • Matrix.single b c (1 : ZMod I.p) :=
    fun b c => by rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hA]
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, hs, map_smul, smul_eq_mul, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- **For a degree-one module, `D(A_ρ)` is spanned by type images**: if every component of the
shape has at most one factor (and the factors are listed), `D(A_ρ)`, a quotient of `M^{dim M}`
(`dualA_eq_sum_liftB`), lies in the span of the images of equivariant maps from the trivial line
and the natural modules of the factors and their duals. -/
theorem dualA_mem_closure_of_lin (hZ : ∀ c ∈ I.shape, c.length ≤ 1 ∧ ∀ f ∈ c, f.idx < I.t)
    (f : DualA I) : f ∈ AddSubgroup.closure (typeImgs I (σA I)) := by
  obtain ⟨y, rfl⟩ := dualA_eq_sum_liftB I f
  refine sum_mem fun b _ => ?_
  exact closure_typeImgs_map I I.repM (σA I) (liftB I b) (liftB_equivariant I b)
    (shape_lin_span I I.shape hZ (y b))

end GroupIso.W10Cogen
