import GroupIso.Classical.Alg.Cogen.W4.FieldCoord

/-!
# The field data: the action in natural coordinates

If the coordinates `ξ = presCoord E : F_p^d → L^n` are bijective and the primitive element `θ`
acts as the root `X` of `L` (`CoordOK`), then a matrix `M` commuting with `θ` acts `L`-linearly in
these coordinates: `ξ(M y) = linMat M · ξ(y)` (`linMat_mulVec`). Hence a representation of a group
by matrices commuting with `θ` is carried by `ξ` to a representation over `L` (`coordRep`); this
is the representation `ρ_i` of `FieldDataOK`.
-/

namespace GroupIso.W4Cogen

open Matrix Module GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.MatrixGroup.W3Coords GroupIso.Classical

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

variable {poly : List ℕ} {n d : ℕ} {E θ : FMat} [Fact (Irreducible (coordField p poly).toPoly)]

/-- The coordinates are bijective and `θ` acts as the root of `L`. -/
structure CoordOK (poly : List ℕ) (n d : ℕ) (E θ : FMat) : Prop where
  bij : Function.Bijective (presCoord (coordField p poly) n E :
    (Fin d → ZMod p) → Fin n → (coordField p poly).K)
  theta : ∀ y, presCoord (coordField p poly) n E ((M[d] θ) *ᵥ y) =
    AdjoinRoot.root (coordField p poly).toPoly • presCoord (coordField p poly) n E y

/-- The coordinates as an `F_p`-linear equivalence. -/
noncomputable def CoordOK.equiv (h : CoordOK (p := p) poly n d E θ) :
    (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin n → (coordField p poly).K) :=
  LinearEquiv.ofBijective (presLin poly n d E) h.bij

theorem CoordOK.equiv_apply (h : CoordOK (p := p) poly n d E θ) (y : Fin d → ZMod p) :
    h.equiv y = presCoord (coordField p poly) n E y := rfl

theorem CoordOK.apply_symm (h : CoordOK (p := p) poly n d E θ) (c : Fin n → (coordField p poly).K) :
    presCoord (coordField p poly) n E (h.equiv.symm c) = c := h.equiv.apply_symm_apply c

/-- The map `c ↦ ξ(M ξ⁻¹ c)`. -/
noncomputable def CoordOK.conj (h : CoordOK (p := p) poly n d E θ)
    (M : Matrix (Fin d) (Fin d) (ZMod p)) :
    (Fin n → (coordField p poly).K) →+ (Fin n → (coordField p poly).K) where
  toFun c := h.equiv (M *ᵥ h.equiv.symm c)
  map_zero' := by simp
  map_add' c c' := by simp [Matrix.mulVec_add]

theorem CoordOK.conj_apply (h : CoordOK (p := p) poly n d E θ)
    (M : Matrix (Fin d) (Fin d) (ZMod p)) (c : Fin n → (coordField p poly).K) :
    h.conj M c = presCoord (coordField p poly) n E (M *ᵥ h.equiv.symm c) := rfl

/-- **A matrix commuting with `θ` acts `L`-linearly in the coordinates.** -/
theorem CoordOK.conj_smul (h : CoordOK (p := p) poly n d E θ)
    {M : Matrix (Fin d) (Fin d) (ZMod p)} (hM : M * (M[d] θ) = (M[d] θ) * M)
    (x : (coordField p poly).K) (c : Fin n → (coordField p poly).K) :
    h.conj M (x • c) = x • h.conj M c := by
  -- the scalars for which this holds form a subalgebra containing the root
  let S : Subalgebra (ZMod p) (coordField p poly).K :=
    { carrier := {x | ∀ c, h.conj M (x • c) = x • h.conj M c}
      mul_mem' := fun {x y} hx hy c => by rw [mul_smul, hx, hy, mul_smul]
      add_mem' := fun {x y} hx hy c => by rw [add_smul, map_add, hx, hy, add_smul]
      algebraMap_mem' := fun r c => by
        rw [algebraMap_smul, algebraMap_smul]
        simp only [CoordOK.conj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_smul,
          Matrix.mulVec_smul] }
  have hroot : AdjoinRoot.root (coordField p poly).toPoly ∈ S := by
    intro c
    have hs : h.equiv.symm (AdjoinRoot.root (coordField p poly).toPoly • c) =
        (M[d] θ) *ᵥ h.equiv.symm c := by
      apply h.equiv.injective
      rw [LinearEquiv.apply_symm_apply, h.equiv_apply, h.theta, ← h.equiv_apply,
        LinearEquiv.apply_symm_apply]
    rw [CoordOK.conj_apply, hs, Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec, h.theta]
    rfl
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hroot)
  have hx : x ∈ S := htop ▸ Algebra.mem_top
  exact hx c

/-- The matrix over `L` of a matrix commuting with `θ`, in the coordinates `ξ`. -/
noncomputable def CoordOK.linMat (h : CoordOK (p := p) poly n d E θ)
    (M : Matrix (Fin d) (Fin d) (ZMod p)) : Matrix (Fin n) (Fin n) (coordField p poly).K :=
  Matrix.of fun a b => h.conj M (Pi.single b 1) a

theorem CoordOK.linMat_mulVec' (h : CoordOK (p := p) poly n d E θ)
    {M : Matrix (Fin d) (Fin d) (ZMod p)} (hM : M * (M[d] θ) = (M[d] θ) * M)
    (c : Fin n → (coordField p poly).K) : h.linMat M *ᵥ c = h.conj M c := by
  conv_rhs => rw [pi_eq_sum_univ c]
  rw [map_sum]
  funext a
  simp only [Matrix.mulVec, dotProduct, CoordOK.linMat, Matrix.of_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h.conj_smul hM, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hs : (Pi.single b 1 : Fin n → (coordField p poly).K) = fun j => if b = j then 1 else 0 := by
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [hs]

/-- **The action in coordinates**: `ξ(M y) = linMat M · ξ(y)`. -/
theorem CoordOK.linMat_mulVec (h : CoordOK (p := p) poly n d E θ)
    {M : Matrix (Fin d) (Fin d) (ZMod p)} (hM : M * (M[d] θ) = (M[d] θ) * M)
    (y : Fin d → ZMod p) :
    h.linMat M *ᵥ presCoord (coordField p poly) n E y =
      presCoord (coordField p poly) n E (M *ᵥ y) := by
  rw [h.linMat_mulVec' hM, CoordOK.conj_apply, ← h.equiv_apply y, LinearEquiv.symm_apply_apply]

theorem CoordOK.linMat_eq (h : CoordOK (p := p) poly n d E θ)
    {M : Matrix (Fin d) (Fin d) (ZMod p)} {N : Matrix (Fin n) (Fin n) (coordField p poly).K}
    (hN : ∀ y, N *ᵥ presCoord (coordField p poly) n E y =
      presCoord (coordField p poly) n E (M *ᵥ y)) (hM : M * (M[d] θ) = (M[d] θ) * M) :
    h.linMat M = N := by
  refine mat_ext_mulVec' fun c => ?_
  obtain ⟨y, rfl⟩ := h.bij.2 c
  rw [h.linMat_mulVec hM, hN]

/-- **The representation over `L`** of a representation by matrices commuting with `θ`. -/
noncomputable def CoordOK.coordRep (h : CoordOK (p := p) poly n d E θ) {G : Type*} [Group G]
    (ρ0 : G →* GL (Fin d) (ZMod p))
    (hc : ∀ g, ((ρ0 g : GL _ _) : Matrix _ _ (ZMod p)) * (M[d] θ) =
      (M[d] θ) * ((ρ0 g : GL _ _) : Matrix _ _ (ZMod p))) :
    G →* GL (Fin n) (coordField p poly).K where
  toFun g := ⟨h.linMat (ρ0 g), h.linMat (ρ0 g⁻¹),
    by
      refine mat_ext_mulVec' fun c => ?_
      obtain ⟨y, rfl⟩ := h.bij.2 c
      rw [← Matrix.mulVec_mulVec, h.linMat_mulVec (hc _), h.linMat_mulVec (hc _),
        Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
        Matrix.one_mulVec, Matrix.one_mulVec],
    by
      refine mat_ext_mulVec' fun c => ?_
      obtain ⟨y, rfl⟩ := h.bij.2 c
      rw [← Matrix.mulVec_mulVec, h.linMat_mulVec (hc _), h.linMat_mulVec (hc _),
        Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        Matrix.one_mulVec, Matrix.one_mulVec]⟩
  map_one' := by
    ext1
    refine mat_ext_mulVec' fun c => ?_
    obtain ⟨y, rfl⟩ := h.bij.2 c
    simp only [map_one, Units.val_one]
    rw [h.linMat_mulVec (by simp), Matrix.one_mulVec, Matrix.one_mulVec]
  map_mul' g g' := by
    ext1
    refine mat_ext_mulVec' fun c => ?_
    obtain ⟨y, rfl⟩ := h.bij.2 c
    simp only [Units.val_mul]
    rw [← Matrix.mulVec_mulVec, h.linMat_mulVec (hc _), h.linMat_mulVec (hc _),
      h.linMat_mulVec (hc _), map_mul, Units.val_mul, Matrix.mulVec_mulVec]

theorem CoordOK.coordRep_mulVec (h : CoordOK (p := p) poly n d E θ) {G : Type*} [Group G]
    (ρ0 : G →* GL (Fin d) (ZMod p))
    (hc : ∀ g, ((ρ0 g : GL _ _) : Matrix _ _ (ZMod p)) * (M[d] θ) =
      (M[d] θ) * ((ρ0 g : GL _ _) : Matrix _ _ (ZMod p))) (g : G) (y : Fin d → ZMod p) :
    ((h.coordRep ρ0 hc g : GL _ _) : Matrix _ _ (coordField p poly).K) *ᵥ
        presCoord (coordField p poly) n E y =
      presCoord (coordField p poly) n E ((ρ0 g : Matrix (Fin d) (Fin d) (ZMod p)) *ᵥ y) :=
  h.linMat_mulVec (hc g) y

end GroupIso.W4Cogen
