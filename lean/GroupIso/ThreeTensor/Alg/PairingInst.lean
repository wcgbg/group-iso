import GroupIso.Prelim.QTMT

/-!
# Instances of `cubic:pairing-transport`: the instance type `PairingInst` of the lemma
`GroupIso.ThreeTensor.cubic_pairing_transport` (`ThreeTensor/Deg3.lean`), with its encoding and
validity. These definitions were moved unchanged from `ThreeTensor/Deg3.lean`, so that the
algorithm files under `ThreeTensor/Alg/` can use them while `Deg3.lean` imports those files.
-/

namespace GroupIso.ThreeTensor

open Turing.MultiTapeTM GroupIso Matrix

/-- The value of a list-coded matrix at `(i, j)` over `F_p`. -/
def entry (p : ℕ) (β : FMat) (i j : ℕ) : ZMod p := decFp p ((β.getD i []).getD j [])

/-- The coordinate vector, in the tensor-module coordinates of the component
`[V₀^*, V₁^*, V₂^*]` (`compMat`: index `c + d₂ (b + d₁ a)`), of the trilinear form with
coefficients `t a b c` on `X₁ × X₂ × X₃`, `dim X_i = d_{i-1}`. -/
def triCoord {K : Type*} (d₁ d₂ D : ℕ) (t : ℕ → ℕ → ℕ → K) : Fin D → K :=
  fun i => t (i / (d₁ * d₂)) ((i / d₂) % d₁) (i % d₂)

/-- An instance of `cubic:pairing-transport`: a degree-3 transporter instance `base` over `F_p`
with tensor module `T = Hom(X₁ ⊗ X₂ ⊗ X₃, F_p) = X₁^* ⊗ X₂^* ⊗ X₃^*` (`X_i` the first three
representations), together with spanning lists `forms[i-1]` of the invariant spaces `B_i` of
bilinear forms on `X_j × X_k` (`{i,j,k} = {1,2,3}`, `j < k`), as `dim X_j × dim X_k` matrices. -/
structure PairingInst where
  base : QTMTInst
  forms : List (List FMat)

namespace PairingInst

/-- Instances as pairs. -/
def equivPair : PairingInst ≃ QTMTInst × List (List FMat) where
  toFun I := (I.base, I.forms)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
noncomputable def enc : PairingInst ↪ List Bool :=
  encOfEquiv equivPair (encPair QTMTInst.enc (encList (encList QTMTInst.encFMat)))

variable (I : PairingInst)

/-- The prime. -/
abbrev p : ℕ := I.base.field.p

/-- The dimensions `dim X_i`. -/
abbrev d (i : ℕ) : ℕ := I.base.d i

/-- The decoded spanning forms of `B_{i+1}`, as matrices. -/
def formMats (i : ℕ) (rows cols : ℕ) : Set (Matrix (Fin rows) (Fin cols) (ZMod I.p)) :=
  {B | ∃ β ∈ I.forms.getD i [], decMat (decFp I.p) rows cols β = B}

/-- The space `B_{i+1}` of bilinear forms. -/
def Bsp (i : ℕ) (rows cols : ℕ) : Submodule (ZMod I.p) (Matrix (Fin rows) (Fin cols) (ZMod I.p)) :=
  Submodule.span (ZMod I.p) (I.formMats i rows cols)

/-- The image of the insertion map `φ(r)(x₁,x₂,x₃) = ∑_i r_i(x_i)(x_j, x_k)`, spanned by the
forms `e_a^* ⊗ β` with `β ∈ B_i` inserted in the other two positions. -/
def pairingImage : Submodule (ZMod I.p) (Fin I.base.D → ZMod I.p) :=
  Submodule.span (ZMod I.p)
    ({w | ∃ a₀ < I.d 0, ∃ β ∈ I.forms.getD 0 [],
        w = triCoord (I.d 1) (I.d 2) I.base.D fun a b c =>
          if a = a₀ then entry I.p β b c else 0} ∪
     {w | ∃ b₀ < I.d 1, ∃ β ∈ I.forms.getD 1 [],
        w = triCoord (I.d 1) (I.d 2) I.base.D fun a b c =>
          if b = b₀ then entry I.p β a c else 0} ∪
     {w | ∃ c₀ < I.d 2, ∃ β ∈ I.forms.getD 2 [],
        w = triCoord (I.d 1) (I.d 2) I.base.D fun a b c =>
          if c = c₀ then entry I.p β a b else 0})

/-- Validity (`cubic:pairing-transport`): `base` is a valid degree-3 instance over `F_p` whose tensor
module is the single component `X₁^* ⊗ X₂^* ⊗ X₃^*`, with `N_base = T` (all of `T`), zero
translations, and `P_base = N ≤ im φ` (the lemma's `N`); the forms are well formed and span
`H`-invariant spaces `B_i` under the induced action `β ↦ ρ_j(h)^{-T} β ρ_k(h)^{-1}`; and the
budget covers `p^(∑ dim V_i + ∑ dim B_i)`, the `O(d)` dimension hypothesis. The transporter
`{h ∈ H : h·t - t' ∈ N}` is then `base.SpecFp`. -/
structure Valid : Prop where
  base : I.base.ValidFp 3
  three : 3 ≤ I.base.dims.length
  shape : I.base.shape = [[⟨0, true, 0⟩, ⟨1, true, 0⟩, ⟨2, true, 0⟩]]
  whole : I.base.Nsp (decFp I.p) = ⊤
  zero_c : I.base.c = []
  forms_len : I.forms.length = 3
  forms_wf : (∀ β ∈ I.forms.getD 0 [], WellFormedMat I.p 1 (I.d 1) (I.d 2) β) ∧
    (∀ β ∈ I.forms.getD 1 [], WellFormedMat I.p 1 (I.d 0) (I.d 2) β) ∧
    (∀ β ∈ I.forms.getD 2 [], WellFormedMat I.p 1 (I.d 0) (I.d 1) β)
  forms_inv : ∀ ρ, I.base.RepOK (decFp I.p) ρ → ∀ h,
    (∀ β ∈ I.Bsp 0 (I.d 1) (I.d 2), (ρ 1 h)⁻¹ᵀ * β * (ρ 2 h)⁻¹ ∈ I.Bsp 0 (I.d 1) (I.d 2)) ∧
    (∀ β ∈ I.Bsp 1 (I.d 0) (I.d 2), (ρ 0 h)⁻¹ᵀ * β * (ρ 2 h)⁻¹ ∈ I.Bsp 1 (I.d 0) (I.d 2)) ∧
    (∀ β ∈ I.Bsp 2 (I.d 0) (I.d 1), (ρ 0 h)⁻¹ᵀ * β * (ρ 1 h)⁻¹ ∈ I.Bsp 2 (I.d 0) (I.d 1))
  N_le : I.base.Psp (decFp I.p) ≤ I.pairingImage
  budget : I.p ^ (I.base.dims.sum + Module.finrank (ZMod I.p) (I.Bsp 0 (I.d 1) (I.d 2)) +
    Module.finrank (ZMod I.p) (I.Bsp 1 (I.d 0) (I.d 2)) +
    Module.finrank (ZMod I.p) (I.Bsp 2 (I.d 0) (I.d 1))) ≤ I.base.budget

end PairingInst

end GroupIso.ThreeTensor
