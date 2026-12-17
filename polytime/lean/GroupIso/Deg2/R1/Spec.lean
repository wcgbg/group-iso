import GroupIso.Deg2.R1.Defs

/-!
# Step R1 of the recursive transporter: specifications of the parts

`transport:the-induced-flag`, `rewrite:step-flag`, with `thm:group-1`(1) (`thm:group-1`). The predicates
describing the parts of the algorithm `findR1` of `Deg2/R1/Defs.lean`:

* `AdOK R f ad`: the adapted data of the modules: invertible basis matrices, levels below the
  dimension, the identity and a single level on the auxiliary modules, and for every
  representation the matrices `B⁻¹ ρ(h) B` are block upper triangular for the levels
  (`mv … a b = 0` when `b` has a smaller level than `a`), with irreducible diagonal blocks on the
  active modules (the composition factors).
* `Adapted R g lv`: the same properties for the representations of the call `g` itself (in
  adapted coordinates).
* `GradeHyp R g lv θ`: `Q` lies in the single grade `θ`: `N ∩ Z_θ ≤ P` and `N ≤ Z_{θ+1} + P`.
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg

variable (R : RootPar)

/-- The decoded basis matrix `B` of the module `i`. -/
noncomputable def bMat (f : CallSt) (ad : List (FMat × FMat × List ℕ)) (i : ℕ) :
    Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p) :=
  decMat (decFp R.p) (f.1.d i) (f.1.d i) (ad.getD i ([], [], [])).1

/-- The decoded inverse basis matrix `B⁻¹` of the module `i`. -/
noncomputable def biMat (f : CallSt) (ad : List (FMat × FMat × List ℕ)) (i : ℕ) :
    Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p) :=
  decMat (decFp R.p) (f.1.d i) (f.1.d i) (ad.getD i ([], [], [])).2.1

/-- A family of `n × n` matrices has no invariant subspace other than `0` and the whole space. -/
def IrrFam {G : Type*} {n : ℕ} (M : G → Matrix (Fin n) (Fin n) (ZMod R.p)) : Prop :=
  ∀ W : Submodule (ZMod R.p) (Fin n → ZMod R.p), (∀ h, W.map (Matrix.toLin' (M h)) ≤ W) →
    W = ⊥ ∨ W = ⊤

/-- The diagonal block of the level `ℓ` of a matrix of the module `i`. -/
def blk (g : CallSt) (lv : List (List ℕ)) (i ℓ : ℕ) {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod R.p)) :
    Matrix (Fin (selLv g lv (i, ℓ)).length) (Fin (selLv g lv (i, ℓ)).length) (ZMod R.p) :=
  compF M (selLv g lv (i, ℓ)).length fun a => (selLv g lv (i, ℓ)).getD a 0

/-- **The adapted data** of the modules of a call (`thm:group-1`(1) and an adapted basis). -/
structure AdOK (f : CallSt) (ad : List (FMat × FMat × List ℕ)) : Prop where
  len : ad.length = f.1.dims.length
  inv : ∀ i, bMat R f ad i * biMat R f ad i = 1
  lt : ∀ i a, a < f.1.d i → levAt (levsOf ad) i a < f.1.d i
  aux : ∀ i < f.1.dims.length, kindOf f i ≠ 0 → bMat R f ad i = 1 ∧ ∀ a, levAt (levsOf ad) i a = 0
  tri : ∀ ρ, f.1.RepOK (decFp R.p) ρ → ∀ i h a b, levAt (levsOf ad) i b < levAt (levsOf ad) i a →
    mv (biMat R f ad i * ρ i h * bMat R f ad i) a b = 0
  irr : ∀ ρ, f.1.RepOK (decFp R.p) ρ → ∀ i, kindOf f i = 0 → ∀ ℓ,
    IrrFam R fun h => blk R f (levsOf ad) i ℓ (biMat R f ad i * ρ i h * bMat R f ad i)

/-- **A call in adapted coordinates** with the levels `lv`. -/
structure Adapted (g : CallSt) (lv : List (List ℕ)) : Prop where
  lt : ∀ i a, a < g.1.d i → levAt lv i a < g.1.d i
  aux : ∀ i < g.1.dims.length, kindOf g i ≠ 0 → ∀ a, levAt lv i a = 0
  tri : ∀ ρ, g.1.RepOK (decFp R.p) ρ → ∀ i h a b, levAt lv i b < levAt lv i a → mv (ρ i h) a b = 0
  irr : ∀ ρ, g.1.RepOK (decFp R.p) ρ → ∀ i, kindOf g i = 0 → ∀ ℓ, IrrFam R fun h => blk R g lv i ℓ (ρ i h)

/-- The call in adapted coordinates has the same group, transporter and parameters. -/
structure BcOK (f J : CallSt) : Prop where
  pre : Pre J R
  grp_eq : grp J R.m = grp f R.m
  tr_eq : tr J R.m = tr f R.m
  m_eq : mOf J = mOf f
  b_eq : bnum J = bnum f
  v_eq : vOf J = vOf f

/-- **`Q` lies in the single grade `θ`** (`ℓ = 1`, `rewrite:step-flag`): `N ∩ Z_θ ≤ P` and
`N ≤ Z_{θ+1} + P`, where `Z_θ` is spanned by the coordinates of label below `θ`. -/
structure GradeHyp (g : CallSt) (lv : List (List ℕ)) (θ : ℕ) : Prop where
  lt : θ < g.1.D
  low : g.1.Nsp (decFp R.p) ⊓ kerSub R.p g.1.D (outOf (kaps g lv) θ) ≤ g.1.Psp (decFp R.p)
  cov : g.1.Nsp (decFp R.p) ≤ kerSub R.p g.1.D (outOf (kaps g lv) (θ + 1)) ⊔ g.1.Psp (decFp R.p)

end GroupIso.Deg2.R1
