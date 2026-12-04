import GroupIso.GroupIsoSec.Characteristic

/-!
# The pair of an automorphism

`group:extension`, `group:main`: an automorphism of `G` restricts to the characteristic subgroup
`A = E(G)` and induces an automorphism of `Q = G / A`; this is a homomorphism `pairOfAut`. Its
image is the group of liftable pairs, its kernel the shears.
-/

namespace GroupIso.Layer

/-! ### The pair of an automorphism -/

section Pairs

variable {G : Type*} [Group G] [Finite G]

instance eachar_normal : (GroupIsoSec.eachar G).Normal := by
  have := GroupIsoSec.eachar_characteristic (G := G)
  infer_instance

theorem apply_mem_eachar (σ : MulAut G) {u : G} (hu : u ∈ GroupIsoSec.eachar G) :
    σ u ∈ GroupIsoSec.eachar G := by
  rw [← GroupIsoSec.map_eachar σ]
  exact ⟨u, hu, rfl⟩

/-- The restriction of an automorphism to the characteristic subgroup `E(G)`. -/
def restrictE (σ : MulAut G) : MulAut (GroupIsoSec.eachar G) where
  toFun u := ⟨σ u, apply_mem_eachar σ u.2⟩
  invFun u := ⟨σ⁻¹ u, apply_mem_eachar σ⁻¹ u.2⟩
  left_inv u := Subtype.ext (by simp)
  right_inv u := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by simp)

/-- **The pair of an automorphism** (`group:extension`): its restriction to `A = E(G)` and the
automorphism it induces on `Q = G / E(G)`. -/
noncomputable def pairOfAut : MulAut G →* MulAut (GroupIsoSec.eachar G) ×
    MulAut (G ⧸ GroupIsoSec.eachar G) where
  toFun σ := (restrictE σ, QuotientGroup.congr _ _ σ (GroupIsoSec.map_eachar σ))
  map_one' := Prod.ext (MulEquiv.ext fun _ => rfl) (MulEquiv.ext fun q => by
    induction q using QuotientGroup.induction_on with
    | H x => rfl)
  map_mul' σ τ := Prod.ext (MulEquiv.ext fun _ => rfl) (MulEquiv.ext fun q => by
    induction q using QuotientGroup.induction_on with
    | H x => rfl)

end Pairs

end GroupIso.Layer
