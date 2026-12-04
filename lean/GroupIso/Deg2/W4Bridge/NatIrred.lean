import GroupIso.Deg2.W4Bridge.NatIrredRoot
import GroupIso.Deg2.R4.StableClassical

/-!
# The natural modules of the classical groups are irreducible over the prime field

`thm:large-component` (1),(4): the standard module `X_i` of the
local classical component, a simple `F_p[S_i]`-module, in natural `K_i`-coordinates), used in the
local step of the proof of `thm:deg3` for the natural modules of the
classical product `D` on the active factors.

* `natRep_addIrreducible`: for a classical group `T ≤ GL(a, K)` in natural coordinates in the
  stable range over a finite field `K`, the natural and the dual module `K^a` have no invariant
  additive subgroups but `0` and `K^a` (irreducibility over `F_p`; over `K` it is
  `GroupIso.Deg2.R2bIndex.natRep_irreducible`). Proved in `Deg2/W4Bridge/NatIrredRoot.lean`.
* `natActD_addIrreducible`: the same for the factors of an explicit central product in the
  stable range, acting through `natActD`.
-/

namespace GroupIso.W4Bridge

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.R2bIndex GroupIso.MatrixGroup Matrix

/-- **The natural and dual modules of a classical group are irreducible over `F_p`** (`thm:large-component`: the standard module `X_i` of `thm:large-component`(1) is a simple `F_p[S_i]`-module,
and `thm:large-component`: it carries natural `K_i`-coordinates; the paper uses without comment that the
natural module, viewed over `F_p`, is simple). For a classical group
`T ≤ GL(a, K)` in natural coordinates in the stable range (`IsClassicalMatrixGroup 64 32`) over a
finite field, an additive subgroup of `K^a` invariant under the natural action (`dual = false`) or
the dual action `g ↦ (g⁻¹)ᵀ` (`dual = true`) is `0` or `K^a`.

Why it is true. The `K`-span of a nonzero invariant subgroup `W` is invariant, hence `K^a`
(`natRep_irreducible`), so `W` is not contained in a proper `K`-subspace. Root elements with a
parameter `c ∈ K` (transvections for `SL` and `Sp`, radical elements of a totally isotropic pair
for `SU`, Siegel transformations for `Ω`) move a suitable `x ∈ W` to `x + c v` with `v ≠ 0`
independent of `c`, so `K v ⊆ W`; the vectors `y` with `K y ⊆ W` form a nonzero invariant
`K`-subspace, hence everything. The dual case follows from the natural one through the
annihilator of `W` under the nondegenerate pairing `(y, w) ↦ Tr_{K/F_p}(y ⬝ w)`
(`natural_addIrred`, `dual_addIrred`). -/
theorem natRep_addIrreducible {K : Type} [Field K] [Fintype K] {a : ℕ}
    {T : Subgroup (GL (Fin a) K)} (hT : IsClassicalMatrixGroup 64 32 T) (dual : Bool)
    (W : AddSubgroup (Fin a → K)) (hW : ∀ g ∈ T, ∀ v ∈ W, natRep dual g *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  cases dual
  · exact natural_addIrred hT W fun g hg v hv => by simpa [natRep_apply] using hW g hg v hv
  · exact dual_addIrred (fun W' hW' => natural_addIrred hT W' hW') W hW

/-- **The natural and dual modules of a stable classical factor are irreducible over `F_p`**,
for the action `natActD` of the cover of an explicit central product. -/
theorem natActD_addIrreducible (cp : CentralProductPres) {p : ℕ} (hcp : cp.Valid p)
    (hst : ∀ F ∈ cp.factors, F.Stable) (j : cp.ι) (dual : Bool)
    (W : AddSubgroup (Fin (cp.factors[j]).n → (cp.factors[j]).K))
    (hW : ∀ x : cp.Cover, ∀ w ∈ W, natActD cp j dual x *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have hF : cp.factors[j] ∈ cp.factors := List.getElem_mem _
  obtain ⟨hFv, -⟩ := hcp.factors _ hF
  have : Fact (cp.factors[j]).field.p.Prime := ⟨hFv.field.prime⟩
  have : Fact (Irreducible (cp.factors[j]).field.toPoly) := ⟨hFv.field.irreducible⟩
  have : Module.Finite (ZMod (cp.factors[j]).field.p) (cp.factors[j]).K :=
    Module.Finite.of_basis (FqLA.powBasis hFv.field)
  have : Finite (cp.factors[j]).K := Module.finite_of_finite (ZMod (cp.factors[j]).field.p)
  let _ : Fintype (cp.factors[j]).K := Fintype.ofFinite _
  have hT := W3R4.isClassical_stable (cp.factors[j]) hFv (hst _ hF)
  refine natRep_addIrreducible hT dual W fun g hg v hv => ?_
  classical
  let x : cp.Cover := fun i => if h : i = j then h ▸ ⟨g, hg⟩ else 1
  have hxj : x j = ⟨g, hg⟩ := by simp [x]
  have := hW x v hv
  rw [natActD, hxj] at this
  rw [natRep_apply]
  cases dual <;> simpa using this

end GroupIso.W4Bridge
