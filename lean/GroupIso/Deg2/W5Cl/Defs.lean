import GroupIso.Deg2.W4Cl.AmbDefs

/-!
# The ambient matrix step of the classical solver: the prime-field space `W`

Definitions for the reduction of Steps C3–C4 (`Deg2.W3Cl.cl_ambient`, `family:projected-equation-construction`) to
its parts, in Subsubsection `family:projected-equation-construction`:

"View the original natural spaces over `F_p` and put `W = ⊕_i (V_i ⊕ V_i^*)` … Let `J` be the
standard hyperbolic pairing matrix on `W`. Include `J` and `CJ` among the fixed matrices for every
block projector and field-multiplication map `C`" (`family:projected-equation-construction`).

* `WIdx R`: the coordinates of `W⁺ = ⊕_i (V_i ⊕ V_i^*) ⊕ F_p`, the space `W` of `family:projected-equation-construction`
  with one trivial coordinate added for the trivial basic modules of the target model (`family:representation-reduction`); its dimension is `2 Σ_i d_i + 1 = O(d)`.
* `gamM R g`: the action of `g ∈ ∏_i GL(V_i)` on `W⁺`, by `g_i` on `V_i`, by the inverse transpose
  on `V_i^*` (`family:projected-equation-construction`) and trivially on the added coordinate; a bilinear form on the
  dual of `W⁺` (a matrix `F`) transforms by `F ↦ gamM g · F · (gamM g)ᵀ`.
* `gInv R`: the elements `g` of `∏_i GL(V_i)` whose action on `W⁺` preserves every bilinear form
  preserved by the group `D` of `R`. It contains `D`. In odd characteristic it lies in the product
  of the containing full classical groups (the forms include the field multiplications and the
  defining forms of the factors, `family:projected-equation-construction`, and quadratic forms are determined by their
  polars, `family:projected-equation-construction`), in which `D` has index `p^{O(d)}` (`family:derived-filter-construction`); this is
  `W5Cl.gInv_index` (`W5Cl/Index.lean`).
* `ModelActs R o ρ₁ ρ₂`: `ρ₁`, `ρ₂` are the actions of `D` on the basic modules of the target model
  listed by `o` (`ReprRedInst.BasicOK`), as in `ReprRedInst.ModelOK`.
-/

namespace GroupIso.W5Cl

open Matrix Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2.Cl GroupIso.Deg2.W3Cl

noncomputable section

variable (R : ReprRedInst)

/-- The coordinates of `W⁺ = ⊕_i (V_i ⊕ V_i^*) ⊕ F_p`. -/
abbrev WIdx : Type := (Σ i : Fin R.t, Fin (R.d i) ⊕ Fin (R.d i)) ⊕ Fin 1

/-- The action `A ⊕ A^{-t}` on `V ⊕ V^*`. -/
def pairBlk {n : ℕ} {K : Type*} [CommRing K] (A : GL (Fin n) K) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks (A : Matrix (Fin n) (Fin n) K) 0 0 ((dualHomR n A : GL (Fin n) K) : Matrix _ _ K)

theorem pairBlk_one {n : ℕ} {K : Type*} [CommRing K] : pairBlk (1 : GL (Fin n) K) = 1 := by
  simp [pairBlk, fromBlocks_one]

theorem pairBlk_mul {n : ℕ} {K : Type*} [CommRing K] (A B : GL (Fin n) K) :
    pairBlk (A * B) = pairBlk A * pairBlk B := by
  simp [pairBlk, fromBlocks_multiply]

/-- **The action on `W⁺`** of `g ∈ ∏_i GL(V_i)`: `g_i` on `V_i`, `g_i^{-t}` on `V_i^*`, and the
identity on the added trivial coordinate (`family:projected-equation-construction`). -/
def gamM : R.Amb →* Matrix (WIdx R) (WIdx R) (ZMod R.p) where
  toFun g := fromBlocks (blockDiagonal' fun i => pairBlk (g i)) 0 0 1
  map_one' := by
    simp only [Pi.one_apply, pairBlk_one]
    exact (congrArg (fromBlocks · 0 0 1) blockDiagonal'_one).trans fromBlocks_one
  map_mul' g h := by
    simp only [Pi.mul_apply, pairBlk_mul, fromBlocks_multiply, ← blockDiagonal'_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]

theorem gamM_mul_inv (g : R.Amb) : gamM R g * gamM R g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem gamM_inv_mul (g : R.Amb) : gamM R g⁻¹ * gamM R g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

/-- `F` is preserved by `g`: `gamM g · F · (gamM g)ᵀ = F`. -/
def Pres (g : R.Amb) (F : Matrix (WIdx R) (WIdx R) (ZMod R.p)) : Prop :=
  gamM R g * F * (gamM R g)ᵀ = F

/-- `F` is preserved by every element of the group `D` of `R`. -/
def DInv (F : Matrix (WIdx R) (WIdx R) (ZMod R.p)) : Prop := ∀ h ∈ R.grp, Pres R h F

/-- **The ambient group** `gInv R`: the elements of `∏_i GL(V_i)` preserving every bilinear form
on (the dual of) `W⁺` that the group `D` preserves. -/
def gInv : Subgroup R.Amb where
  carrier := {g | ∀ F, DInv R F → Pres R g F}
  one_mem' := by
    intro F _
    simp [Pres]
  mul_mem' := by
    intro g h hg hh F hF
    have h1 := hg F hF
    have h2 := hh F hF
    simp only [Pres, map_mul, Matrix.transpose_mul] at h1 h2 ⊢
    calc gamM R g * gamM R h * F * ((gamM R h)ᵀ * (gamM R g)ᵀ)
        = gamM R g * (gamM R h * F * (gamM R h)ᵀ) * (gamM R g)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = F := by rw [h2, h1]
  inv_mem' := by
    intro g hg F hF
    have h1 := hg F hF
    simp only [Pres] at h1 ⊢
    calc gamM R g⁻¹ * F * (gamM R g⁻¹)ᵀ
        = gamM R g⁻¹ * (gamM R g * F * (gamM R g)ᵀ) * (gamM R g⁻¹)ᵀ := by rw [h1]
      _ = (gamM R g⁻¹ * gamM R g) * F * (gamM R g⁻¹ * gamM R g)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = F := by rw [gamM_inv_mul]; simp

theorem grp_le_gInv : R.grp ≤ gInv R := fun _ hg _ hF => hF _ hg

/-- **The actions on the basic modules of the target model** listed by `o`: `ρ₁ j`, `ρ₂ j` are the
actions of `D` on the two basic modules of the summand `j`, given by their coordinates
(`ReprRedInst.BasicOK`), as in `ReprRedInst.ModelOK` (`family:representation-reduction`, `family:odd-target-models`). -/
def ModelActs (o : ReprRedOut) (ρ₁ : ∀ j, R.grp →* GL (Fin (o.model.S j).a) (o.model.S j).L)
    (ρ₂ : ∀ j, R.grp →* GL (Fin (o.model.S j).b) (o.model.S j).L) : Prop :=
  ∀ j, R.BasicOK (o.model.S j).field (o.model.S j).a (o.model.S j).src₁ (o.model.S j).coord₁
      (ρ₁ j) ∧
    R.BasicOK (o.model.S j).field (o.model.S j).b (o.model.S j).src₂ (o.model.S j).coord₂ (ρ₂ j)

/-- `((a + b).val : ZMod q) = a.val + b.val` when `q = P`. -/
theorem cast_val_add {P q : ℕ} [NeZero P] (h : q = P) (a b : ZMod P) :
    (((a + b).val : ℕ) : ZMod q) = ((a.val : ℕ) : ZMod q) + ((b.val : ℕ) : ZMod q) := by
  subst h
  rw [ZMod.val_add, ZMod.natCast_mod, Nat.cast_add]

/-- The input format of the steps: an instance, the answer of `family:representation-reduction`
and two vectors. -/
abbrev encStepIn : QTMTInst × ReprRedOut × FVec × FVec ↪ List Bool :=
  encPair QTMTInst.enc (encPair ReprRedOut.enc (encPair QTMTInst.encFVec QTMTInst.encFVec))

end

end GroupIso.W5Cl
