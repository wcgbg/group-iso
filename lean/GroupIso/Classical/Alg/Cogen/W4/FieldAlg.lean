import GroupIso.Classical.Alg.ReprRed
import GroupIso.MatrixGroup.LC.CoordsXi

/-!
# The field data of the factors of `family:representation-reduction`: the algorithm

Step 1 of the proof of `family:representation-reduction` works with the
fields, natural coordinates and dual coordinates of the classical factors: "All constructions use
the input fields" (`family:representation-reduction`), and the target models are given "with the field and
action data" (`family:representation-reduction`, `family:odd-target-models`). The Lean input `ReprRedInst` lists only the
`F_p`-matrices of the generators on the natural modules `V_i = F_p^{d_i}` (the classical structure
is a promise, `ReprRedInst.ClassicalWitness`), so the field data are computed here, as in
`thm:large-component` (`matrix:local-structural-input-its-construction`, `MatrixGroup.W3Coords.natCoords`):

1. **The field.** A basis of the commutant `End_D(V_i)` of the listed matrices of factor `i`, by
   linear equations (`interBasis`); it is the defining field `K_i` acting by scalars
   (`matrix:local-structural-input-its-construction`). A primitive element `θ` is found by enumerating the commutant
   (`primElt`, at most `p^{d_i} ≤ budget` candidates), and its minimal polynomial `poly`
   (`polyOf`) presents `L_i = F_p[X]/(poly) ≅ K_i`.
2. **Natural coordinates.** A greedy `L_i`-basis `b_1, …, b_n` of `V_i` among the unit vectors
   (`kBasis`, listing the `F_p`-basis `θ^t b_j` at index `j f + t`), and the coordinate matrix
   `E = (θ^t b_j)⁻¹` (`colsMatR` of the coordinates of the unit vectors, `unitCoords`): the map
   `presCoord E : V_i → L_i^n` is `L_i`-linear and carries the action of `D` to an `L_i`-linear
   one.
3. **Dual coordinates.** The coordinates `E^* = (1_n ⊗ T⁻¹) R` of the dual module `V_i^*`, where
   `T = (Tr_{L_i/F_p}(θ^{s+t}))_{s,t}` is the Gram matrix of the trace form in the power basis
   (`trMat`) and `R` has rows `θ^t b_j`: then `Tr(η(w)ᵀ ξ(v)) = wᵀ v` for `ξ = presCoord E`,
   `η = presCoord E^*`, so `η` carries the contragredient action `g ↦ g^{-T}` over `F_p` to the
   contragredient `ρ(g)^{-T}` over `L_i`.

* `fieldOf`: the data `(poly, n, E, E^*)` of one factor; `fieldData`: all factors.
* `FieldDataOK`: the specification. For each factor, `L_i` is a valid presented field and, for a
  representation `ρ_i` of `D` on `L_i^{n}`, `E` and `E^*` are coordinates of basic modules in the
  sense of `ReprRedInst.BasicOK` (the natural module with `ρ_i`, its dual with `ρ_i^{-T}`), and
  `ρ_i` is a basic module (`IsBasicRep`) for every classical witness.
-/

namespace GroupIso.W4Cogen

open GroupIso.Classical GroupIso.MatrixGroup.W3Coords GroupIso.GroupIsoSec.ModAlg
  GroupIso.MatrixGroup.Alg Turing.MultiTapeTM

/-! ### The algorithm -/

/-- The listed matrices of the factor `i`: the `i`-th component of every generator. -/
def facMats (gens : List (List FMat)) (i : ℕ) : List FMat := gens.map fun r => r.getD i []

/-- `Tr_{L/F_p}(θ^k)` for `L = F_p[X]/(poly)`, as a natural below `p`: the sum over `i < f` of
the coordinate `i` of `θ^{k+i}` (the trace of multiplication by `θ^k` in the power basis). -/
def trElt (F : FieldPres) (k : ℕ) : ℕ :=
  (List.range F.deg).foldl
    (fun acc i => (acc + (FqLA.red F (List.replicate (k + i) 0 ++ [1])).getD i 0) % max F.p 1) 0

/-- The Gram matrix `T = (Tr(θ^{s+t}))_{s,t < f}` of the trace form in the power basis. -/
def trMat (F : FieldPres) : FMat :=
  (List.range F.deg).map fun s => (List.range F.deg).map fun t => [trElt F (s + t)]

/-- The dual coordinate matrix `(1_n ⊗ T⁻¹) R` (`d × d`, `d = n f`), where `R` has rows `Sv`. -/
def dualCoord (p d f n : ℕ) (Tinv : FMat) (Sv : List FVec) : FMat :=
  matMulF p d (Alg.blockDiagL n f f Tinv) Sv

/-- **The field data of one factor** from its listed matrices `xs` on `F_p^d`: the polynomial of
the field `L`, the natural dimension `n`, the coordinate matrix `E` and the dual coordinate
matrix `E^*`. -/
def fieldOf (p d budget : ℕ) (xs : List FMat) : List ℕ × ℕ × FMat × FMat :=
  let Cb := interBasis p d d (xs.map fun X => (X, X))
  let θ := primElt p d budget Cb
  let poly := polyOf p d Cb.length θ
  let kb := kBasis p d Cb.length θ
  (poly, kb.1, colsMatR d (unitCoords p d kb.2),
    dualCoord p d (poly.length - 1) kb.1 (invL p (poly.length - 1) (trMat ⟨p, poly⟩)) kb.2)

/-- The field data `(poly_i, n_i, E_i, E_i^*)`, one entry per factor. -/
abbrev FieldData : Type := List (List ℕ × ℕ × FMat × FMat)

/-- The encoding of field data. -/
noncomputable abbrev encFD : FieldData ↪ List Bool :=
  encList (encPair (encList encUnary) (encPair encUnary (encPair QTMTInst.encFMat
    QTMTInst.encFMat)))

/-- **The field data of an instance**: `fieldOf` on the listed matrices of every factor. -/
def fieldData (I : ReprRedInst) : FieldData :=
  (List.range I.t).map fun i => fieldOf I.p (I.d i) I.budget (facMats I.gens i)

/-! ### The specification -/

/-- The entry of factor `i`. -/
abbrev fdAt (fd : FieldData) (i : ℕ) : List ℕ × ℕ × FMat × FMat := fd.getD i ([], 0, [], [])

/-- The presented field `L_i` of factor `i`. -/
abbrev fdField (p : ℕ) (fd : FieldData) (i : ℕ) : FieldPres := ⟨p, (fdAt fd i).1⟩

/-- **The specification of the field data** (`family:representation-reduction`, `matrix:local-structural-input-its-construction`). There is
one entry per factor, and for every factor `i`: the field `L_i = F_p[X]/(poly_i)` is a valid
presented field, and there is a representation `ρ_i` of `D` on `L_i^{n_i}` such that

* `E_i` gives natural coordinates: `presCoord E_i : F_p^{d_i} → L_i^{n_i}` is bijective and
  carries the action of `D` on `V_i` to `ρ_i` (`BasicOK` with source `(i, false)`);
* `E_i^*` gives dual coordinates: `presCoord E_i^*` is bijective and carries the contragredient
  action `g ↦ g^{-T}` on `F_p^{d_i}` to `ρ_i^{-T}` (`BasicOK` with source `(i, true)`);
* for every classical witness `(Fs, Φ)`, `ρ_i ∘ Φ` is a basic module (a natural module of the
  factor `i` restricted along a field embedding `L_i → K_i`, `IsBasicRep`). -/
def FieldDataOK (I : ReprRedInst) [Fact I.p.Prime] (fd : FieldData) : Prop :=
  fd.length = I.t ∧ ∀ i < I.t, (fdField I.p fd i).Valid ∧
    ∀ [Fact (Irreducible (fdField I.p fd i).toPoly)],
      ∃ ρ : I.grp →* GL (Fin (fdAt fd i).2.1) (fdField I.p fd i).K,
        I.BasicOK (fdField I.p fd i) (fdAt fd i).2.1 (some (i, false)) (fdAt fd i).2.2.1 ρ ∧
        I.BasicOK (fdField I.p fd i) (fdAt fd i).2.1 (some (i, true)) (fdAt fd i).2.2.2
          ((dualHom (fdAt fd i).2.1).comp ρ) ∧
        ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
          IsBasicRep Fs (ρ.comp Φ)

end GroupIso.W4Cogen
