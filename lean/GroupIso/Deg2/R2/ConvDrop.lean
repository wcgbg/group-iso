import GroupIso.Deg2.R2.ConvPres

/-!
# The conversion: deleting unused converted factors

`rewrite:step-flag` ("delete unused factors") and `transport:charge-conversion-dimension-it-removes` (the pullback uses only the
labelled tensor summands present in the call). A factor module to be converted that occurs in no
tensor summand cannot become an auxiliary module (every selected part of an auxiliary module
occurs in some position, `BookOK.used`), and it does not change the tensor module. The drop
step deletes such modules and renumbers the factors of the tensor summands.

* `usedB f i`: the factor module `i` occurs in some tensor summand.
* `keepIdx f del`: the indices of the modules kept.
* `DropOK`: the specification: the invariants, the same group, transporter and `m`, `b` and `v`
  do not grow, and the kept modules are those of `f` in order, with the same kinds, dimensions,
  generator matrices and occurrence.
* `conv_drop` (stated and proved in `Deg2/R2/ConvDropMain.lean`): the drop step is computable in
  polynomial time.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Turing.MultiTapeTM Matrix

/-- The factor module `i` occurs in some tensor summand. -/
def usedB (f : CallSt) (i : ℕ) : Bool :=
  (f.1.shape.map (List.map Factor.idx)).any fun c => c.any fun x => x == i

/-- The indices `i < nmod f` of the modules kept by the drop step (`del i = false`), in order. -/
def keepIdx (f : CallSt) (del : List Bool) : List ℕ :=
  (List.range (nmod f)).filter fun i => !del.getD i false

/-- **The specification of the drop step**: `f₁` satisfies the invariants, has the group,
transporter and `m` of `f`, `b` and `v` do not grow, and its modules are the modules of `f` with
`del i = false`, in order, with the same kinds, dimensions, generator matrices and occurrence. -/
structure DropOK (R : RootPar) (f : CallSt) (del : List Bool) (f₁ : CallSt) : Prop where
  pre : Pre f₁ R
  gens_eq : f₁.1.gens = f.1.gens
  deg_eq : f₁.1.m = f.1.m
  tr_eq : tr f₁ R.m = tr f R.m
  m_eq : mOf f₁ = mOf f
  b_le : bnum f₁ ≤ bnum f
  v_le : vOf f₁ ≤ vOf f
  nmod_eq : nmod f₁ = (keepIdx f del).length
  kind : ∀ i < nmod f₁, kindOf f₁ i = kindOf f ((keepIdx f del).getD i 0)
  dim : ∀ i < nmod f₁, f₁.1.d i = f.1.d ((keepIdx f del).getD i 0)
  reps : ∀ j < f.1.gens.length, ∀ i < nmod f₁,
    (f₁.1.reps.getD j []).getD i [] = (f.1.reps.getD j []).getD ((keepIdx f del).getD i 0) []
  used : ∀ i < nmod f₁, usedB f₁ i = usedB f ((keepIdx f del).getD i 0)

-- `conv_drop` moved, unchanged, to `Deg2/R2/ConvDropMain.lean`, where it is proved.

end GroupIso.Deg2.W3Convert
