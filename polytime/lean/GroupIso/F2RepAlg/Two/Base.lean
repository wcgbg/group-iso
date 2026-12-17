import GroupIso.F2RepAlg.SSQ
import GroupIso.MTC.Alg.W7.FlagStep
import GroupIso.MTC.Alg.W6.LayerDefs

/-!
# Characteristic two: instances with an arbitrary `*`-stable subalgebra

`linear:represented-algebra-outputs` ("The represented-algebra outputs", characteristic `2`): "the proofs of
Lemmas `lem:semisimple-quotient`, `lem:lifting-to-affine-transport` and
`lem:obstruction-space-structure` use only the represented algebra, its involution, its radical
filtration, and this faithful dimension bound". This file sets up the generalization of the
radical-layer machinery of `MTC/Alg/W6/LayerDefs.lean` and `MTC/Alg/W7/FlagStep.lean`
from the algebra `FAlg B` of eq. (4.2) to
an arbitrary unital subalgebra `F ≤ E = M(n, q) × M(n, q)` stable under the exchange-transpose
involution.

* `GInst`: an instance of the norm equation (`NormInst`) together with a subalgebra `F`; the
  algorithms never read the tuple `B` and are applied to the underlying `NormInst`.
* `GInst.Valid`: as `NormInst.Valid`, with `GValid` (the basis spans `F`, `F` is `*`-stable,
  `h ∈ F^×`, `h^* = h`) in place of `SSQInst.ValidOver`.
* `GInst.FF`, `GInst.JJ`, `GInst.SolMod`, `GInst.GensMod`, `GInst.LayerSpec`: the states and the
  specification of one layer (`thm:matrix-tuple-now`).
* `KerSG`, `ImSG`, `flagUG`, `FlagSpecG`, `radLayerS`: the flag of `layer_flag` and the radical
  layer `(estar, F, J^i, J^{i+1})`.
-/

namespace GroupIso.F2RepAlg

open GroupIso.MTC GroupIso.W6MTC GroupIso.W7MTC

/-- A norm-equation instance together with a subalgebra `F ≤ E`, the algebra in which the
equation is solved. -/
structure GInst extends NormInst where
  /-- The algebra `F`. -/
  F : Subalgebra toNormInst.field.K (E toNormInst.n toNormInst.field.K)

instance : Coe GInst NormInst := ⟨GInst.toNormInst⟩

namespace GInst

variable (x : GInst)

/-- The algebra `F`. -/
noncomputable abbrev FF : Subalgebra x.field.K (E x.n x.field.K) := x.F

/-- The radical `J = rad F`. -/
noncomputable abbrev JJ : Submodule x.field.K (E x.n x.field.K) := radS x.F

/-- **Validity over `F_q`, `q = 2^f`, relative to `F`**: as `NormInst.Valid`, with `GValid` in
place of `SSQInst.ValidOver`. -/
def Valid : Prop :=
  x.field.Valid ∧ x.field.p = 2 ∧ GValid x.toSSQ x.F ∧ x.field.p ^ (x.field.deg * x.n) ≤ x.budget

/-- `w` solves the norm equation modulo `J^i`: `w ∈ F^×` and `w^* w - h ∈ J^i`. -/
def SolMod (i : ℕ) (w : FPair) : Prop :=
  ∃ y : (E x.n x.field.K)ˣ, (y : E x.n x.field.K) = decPair x.field.dec x.n w ∧
    (y : E x.n x.field.K) ∈ x.FF ∧
    estar x.n x.field.K y * y - x.hh ∈ x.JJ ^ i

/-- The listed units lie in `H_i = {g ∈ F^× : g^* g - 1 ∈ J^i}` and generate it modulo
`1 + J^i`. -/
def GensMod (i : ℕ) (S : List FPair) : Prop :=
  ∃ gs : List (E x.n x.field.K)ˣ,
    List.Forall₂ (fun (l : FPair) (u : (E x.n x.field.K)ˣ) => decPair x.field.dec x.n l = u) S gs ∧
    (∀ u ∈ gs, (u : E x.n x.field.K) ∈ x.FF ∧
      estar x.n x.field.K u * u - 1 ∈ x.JJ ^ i) ∧
    ∀ g : (E x.n x.field.K)ˣ, (g : E x.n x.field.K) ∈ x.FF →
      estar x.n x.field.K g * g - 1 ∈ x.JJ ^ i →
      ∃ w ∈ Subgroup.closure {v | v ∈ gs}, (g : E x.n x.field.K) - w ∈ x.JJ ^ i

/-- The specification of one layer, from layer `i` to layer `i + 1` (as `NormInst.LayerSpec`). -/
def LayerSpec (i : ℕ) (out : Option FPair × List FPair) : Prop :=
  match out.1 with
  | none => ¬∃ y : (E x.n x.field.K)ˣ, (y : E x.n x.field.K) ∈ x.FF ∧
      estar x.n x.field.K y * y - x.hh ∈ x.JJ ^ (i + 1)
  | some w => x.SolMod (i + 1) w ∧ x.GensMod (i + 1) out.2 ∧ out.2.length ≤ x.genBound

end GInst

/-! ### The flag of one layer -/

noncomputable section Spec

variable (x : GInst)

/-- The preimage `{z ∈ J^i : z + z^* ∈ J^{i+1}}` of `W_i` in `J^i`. -/
def KerSG (i : ℕ) : Submodule x.field.K (E x.n x.field.K) :=
  x.JJ ^ i ⊓ (x.JJ ^ (i + 1)).comap (LinearMap.id + (estar x.n x.field.K).toLin)

/-- The preimage `{y + y^* + w : y ∈ J^i, w ∈ J^{i+1}}` of `E_i` in `J^i`. -/
def ImSG (i : ℕ) : Submodule x.field.K (E x.n x.field.K) :=
  (x.JJ ^ i).map (LinearMap.id + (estar x.n x.field.K).toLin) ⊔ x.JJ ^ (i + 1)

/-- The flag: `U_0` spanned by `U0` and `U_{j+1}` spanned by `fl[j]`. -/
def flagUG (U0 : List FPair) (fl : List (List FPair)) : ℕ → Submodule x.field.K (E x.n x.field.K)
  | 0 => spanP x U0
  | j + 1 => spanP x (fl.getD j [])

/-- The specification of `layer_flag` at layer `i`, relative to `F` (as `W7MTC.FlagSpec`). -/
structure FlagSpecG (i : ℕ) (out : FlagOut) : Prop where
  rad : spanP x out.1 = x.JJ ^ i
  rad' : spanP x out.2.1 = x.JJ ^ (i + 1)
  bot : spanP x out.2.2.1 = ImSG x i
  chain : ∀ j < out.2.2.2.length,
    flagUG x out.2.2.1 out.2.2.2 j < flagUG x out.2.2.1 out.2.2.2 (j + 1)
  top : flagUG x out.2.2.1 out.2.2.2 out.2.2.2.length = KerSG x i
  invariant : ∀ j ≤ out.2.2.2.length, ∀ a ∈ x.FF, ∀ z ∈ flagUG x out.2.2.1 out.2.2.2 j,
    a * z * estar x.n x.field.K a ∈ flagUG x out.2.2.1 out.2.2.2 j
  dims : ∀ j < out.2.2.2.length,
    Module.finrank x.field.K ↥(flagUG x out.2.2.1 out.2.2.2 (j + 1)) ≤
      Module.finrank x.field.K ↥(flagUG x out.2.2.1 out.2.2.2 j) + 2 * x.n

end Spec

/-- The radical layer `(estar, F, J^i, J^{i+1})`, `i ≥ 1`, of a `*`-stable subalgebra `F`, in
characteristic `2` (as `W7MTC.radLayer`, `subsec:lifting`). -/
noncomputable def radLayerS {K : Type*} [CommRing K] [CharP K 2] {n : ℕ} (F : Subalgebra K (E n K))
    (hS : StarStable F) (i : ℕ) (hi : 1 ≤ i) : Layer K (E n K) where
  σ := estar n K
  F := F
  I := radS F ^ i
  I' := radS F ^ (i + 1)
  two := by
    have h : ((2 : ℕ) : E n K) = 0 := by
      rw [← map_natCast (algebraMap K (E n K)), CharP.cast_eq_zero, map_zero]
    exact_mod_cast h
  F_star := hS
  I_le_F := (isSIdeal_radS_pow (F := F) i hi).le
  I'_le_I := radS_pow_succ_le i hi
  I_star := fun _ hz => estar_mem_radS_pow hS i hz hi
  I'_star := fun _ hz => estar_mem_radS_pow hS (i + 1) hz (by omega)
  I_mul_left := (isSIdeal_radS_pow (F := F) i hi).mul_left
  I_mul_right := (isSIdeal_radS_pow (F := F) i hi).mul_right
  I'_mul_left := (isSIdeal_radS_pow (F := F) (i + 1) (by omega)).mul_left
  I'_mul_right := (isSIdeal_radS_pow (F := F) (i + 1) (by omega)).mul_right
  sq := fun y hy z hz => by
    have : y * z ∈ radS F ^ (i + i) := by rw [pow_add]; exact Submodule.mul_mem_mul hy hz
    have hle := radS_pow_le_pow (F := F) (i + 1) (by omega) (i - 1)
    rw [show i + 1 + (i - 1) = i + i by omega] at hle
    exact hle this
  unit := fun y hy => radS_unit (radS_pow_le_radS i hi hy)

end GroupIso.F2RepAlg
