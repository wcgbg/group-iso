import GroupIso.MTC.Alg.W6.LayerDefs
import GroupIso.MTC.RadLayer

/-!
# The radical powers and the obstruction flag of one layer

`thm:matrix-tuple-now` ("Compute `J = rad F` and its powers") and the algorithmic part of
`lem:obstruction-space-structure`: for the layer `i ≥ 1` of the
algebra `F` of a `NormInst`, bases of `J^i` and `J^{i+1}` and an invariant flag of
`Q_i = W_i/E_i` with quotients of dimension at most `2n` (`subsec:lifting`). Both use the
matrix factors of `struct:algebra` (`Cited.ron90_radical`, `Cited.ron90_quotient`).

The flag is given by subspaces of `E = M(n) × M(n)` between the preimages of `E_i` and `W_i` in
`J^i` (`Layer.Im` and `Layer.Ker` of `MTC/Lifting.lean`):

  `ImS = {y + y^* + w : y ∈ J^i, w ∈ J^{i+1}} = U_0 < U_1 < ⋯ < U_r = KerS = {z ∈ J^i : z + z^* ∈ J^{i+1}}`,

each stable under `z ↦ a z a^*` for `a ∈ F` (the action `Φ` of `lem:obstruction-space-structure`, which contains
the linear parts `L_g`, `lem:obstruction-space-structure`), with `dim U_{j+1} ≤ dim U_j + 2n` (`lem:obstruction-space-structure`). Such a flag exists by `exists_isInternal_phi` (`MTC/Obstruction.lean`), which gives
`Φ`-stable summands of `Q_i` of dimension at most `2n`, through their partial sums and preimages.

* `spanP`, `KerS`, `ImS`, `flagU`, `FlagSpec`: the specification.
* `radLayer`: the `Layer` with data `(estar, F, J^i, J^{i+1})` (the construction of
  `exists_radLayer`, as a definition).

The computation, `layer_flag`, is proved in `FlagThm.lean` (moved there unchanged, so that it can
use the list routines of `Defs.lean`, which import this file).
-/

namespace GroupIso.W7MTC

open Turing.MultiTapeTM GroupIso.MTC GroupIso.W6MTC

/-- The output of `layer_flag`: lists spanning `J^i`, `J^{i+1}` and `U_0`, and lists spanning
`U_1, …, U_r`. -/
abbrev FlagOut : Type := List FPair × List FPair × List FPair × List (List FPair)

/-- The encoding of the outputs of `layer_flag`. -/
abbrev encFlagOut : FlagOut ↪ List Bool :=
  encPair (encList encFPair) (encPair (encList encFPair) (encPair (encList encFPair)
    (encList (encList encFPair))))

/-- The encoding of the inputs of `layer_flag`: the instance and the layer `i`. -/
noncomputable abbrev encFlagIn : NormInst × ℕ ↪ List Bool := encPair NormInst.enc encUnary

noncomputable section Spec

variable (x : NormInst)

/-- The span of the decoded pairs of a list. -/
def spanP (L : List FPair) : Submodule x.field.K (E x.n x.field.K) :=
  Submodule.span x.field.K (Set.range fun j : Fin L.length => decPair x.field.dec x.n L[j])

/-- The preimage `{z ∈ J^i : z + z^* ∈ J^{i+1}}` of `W_i = ker(1 + s_i)` in `J^i`. -/
def KerS (i : ℕ) : Submodule x.field.K (E x.n x.field.K) :=
  x.JJ ^ i ⊓ (x.JJ ^ (i + 1)).comap (LinearMap.id + (estar x.n x.field.K).toLin)

/-- The preimage `{y + y^* + w : y ∈ J^i, w ∈ J^{i+1}}` of `E_i = im(1 + s_i)` in `J^i`. -/
def ImS (i : ℕ) : Submodule x.field.K (E x.n x.field.K) :=
  (x.JJ ^ i).map (LinearMap.id + (estar x.n x.field.K).toLin) ⊔ x.JJ ^ (i + 1)

/-- The flag: `U_0` spanned by `U0` and `U_{j+1}` spanned by `fl[j]`. -/
def flagU (U0 : List FPair) (fl : List (List FPair)) : ℕ → Submodule x.field.K (E x.n x.field.K)
  | 0 => spanP x U0
  | j + 1 => spanP x (fl.getD j [])

/-- The specification of `layer_flag` at layer `i`: `out = (Jb, J1b, U0, fl)` with `Jb` spanning
`J^i`, `J1b` spanning `J^{i+1}`, and a strict flag `ImS = U_0 < ⋯ < U_r = KerS` of subspaces
stable under `z ↦ a z a^*` for `a ∈ F`, with `dim U_{j+1} ≤ dim U_j + 2n`. -/
structure FlagSpec (i : ℕ) (out : FlagOut) : Prop where
  rad : spanP x out.1 = x.JJ ^ i
  rad' : spanP x out.2.1 = x.JJ ^ (i + 1)
  bot : spanP x out.2.2.1 = ImS x i
  chain : ∀ j < out.2.2.2.length,
    flagU x out.2.2.1 out.2.2.2 j < flagU x out.2.2.1 out.2.2.2 (j + 1)
  top : flagU x out.2.2.1 out.2.2.2 out.2.2.2.length = KerS x i
  invariant : ∀ j ≤ out.2.2.2.length, ∀ a ∈ x.FF, ∀ z ∈ flagU x out.2.2.1 out.2.2.2 j,
    a * z * estar x.n x.field.K a ∈ flagU x out.2.2.1 out.2.2.2 j
  dims : ∀ j < out.2.2.2.length,
    Module.finrank x.field.K ↥(flagU x out.2.2.1 out.2.2.2 (j + 1)) ≤
      Module.finrank x.field.K ↥(flagU x out.2.2.1 out.2.2.2 j) + 2 * x.n

end Spec

/-- The radical layer `(estar, F, J^i, J^{i+1})`, `i ≥ 1`, in characteristic `2` (the
construction of `exists_radLayer`, `subsec:lifting`). -/
def radLayer {K : Type*} [CommRing K] [CharP K 2] {m n : ℕ} (B : Fin m → Matrix (Fin n) (Fin n) K)
    (i : ℕ) (hi : 1 ≤ i) : Layer K (E n K) where
  σ := estar n K
  F := FAlg B
  I := radF B ^ i
  I' := radF B ^ (i + 1)
  two := by
    have h : ((2 : ℕ) : E n K) = 0 := by
      rw [← map_natCast (algebraMap K (E n K)), CharP.cast_eq_zero, map_zero]
    exact_mod_cast h
  F_star := fun _ ha => estar_mem_FAlg ha
  I_le_F := (isFIdeal_radF_pow (B := B) i hi).le
  I'_le_I := radF_pow_succ_le i hi
  I_star := fun _ hz => estar_mem_radF_pow i hz hi
  I'_star := fun _ hz => estar_mem_radF_pow (i + 1) hz (by omega)
  I_mul_left := (isFIdeal_radF_pow (B := B) i hi).mul_left
  I_mul_right := (isFIdeal_radF_pow (B := B) i hi).mul_right
  I'_mul_left := (isFIdeal_radF_pow (B := B) (i + 1) (by omega)).mul_left
  I'_mul_right := (isFIdeal_radF_pow (B := B) (i + 1) (by omega)).mul_right
  sq := fun y hy z hz => by
    have : y * z ∈ radF B ^ (i + i) := by rw [pow_add]; exact Submodule.mul_mem_mul hy hz
    have hle := radF_pow_le_pow (B := B) (i + 1) (by omega) (i - 1)
    rw [show i + 1 + (i - 1) = i + i by omega] at hle
    exact hle this
  unit := fun y hy => radF_unit (radF_pow_le_radF i hi hy)

end GroupIso.W7MTC
