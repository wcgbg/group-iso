import GroupIso.MatrixGroup.AltDom.ActAssemble

/-!
# `thm:alternating-dominant-actions`, item 2: the assembled homomorphism

`thm:alternating-dominant-actions`. The matrices `Rmat h` form a homomorphism `RHom` on `H` ("in a product of two
group elements the intermediate transversals cancel, proving the group law", `thm:alternating-dominant-actions`):
`cBG_mul`, `Rmat_mul`, `Rmat_one`.
-/

namespace GroupIso.W4AltDom

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Local
open GroupIso.MatrixGroup.W3AltDom
open LCLinks (IsLift)
open Matrix

section Hom

variable {ba : LargeCompInst × ℕ → LC.BlockOut} {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
  {rz : AltRealInst → AltRealOut} {J : AltDomInst}

set_option hygiene false in
local notation "𝔭" => J.base.base.p
set_option hygiene false in
local notation "𝔡" => J.base.base.d
set_option hygiene false in
local notation "𝓗" => J.base.base.H
set_option hygiene false in
local notation "𝔬" => J.base.flag
set_option hygiene false in
local notation "𝔱" => FlagOut.t J.base.flag

variable [Fact (𝔭).Prime]

/-- **The orbit of an alternating block**: its image under `h ∈ H` is alternating, with the
same representative. -/
theorem alt_facts (htr : TrSpec tr) {c₀ C_star : ℕ} (hc₀ : 69 ≤ c₀) (hJ : J.Valid c₀ C_star)
    {bits : List Bool}
    (hbits : ∀ s < 𝔱, (bits.getD s false = true ↔ IsAltLocal 𝓗 𝔬 J.comp.1 s))
    (h : 𝓗) {s : ℕ} (hs : s < 𝔱) (hbs : bits.getD s false = true) :
    τH hJ.1 h s < 𝔱 ∧ bits.getD (τH hJ.1 h s) false = true ∧
      repOf tr J (τH hJ.1 h s) = repOf tr J s ∧ repOf tr J s < 𝔱 ∧
      sameOrb tr J (repOf tr J s) s = true ∧ sameOrb tr J (repOf tr J s) (τH hJ.1 h s) = true := by
  have hτ := τH_lt hJ.1 h hs
  have hU := τH_spec hJ.1 h hs
  have hso : SameOrbit J s (τH hJ.1 h s) := ⟨h, h.2, hU⟩
  obtain ⟨hr, hrs, hro⟩ := repOf_spec J htr hJ.1 hs
  refine ⟨hτ, (hbits _ hτ).2 (isAltLocal_of_map hc₀ hJ h.2 hs hτ hU ((hbits s hs).1 hbs)),
    (repOf_eq J htr hJ.1 hs hτ hso).symm, hr, hrs, ?_⟩
  rw [sameOrb_iff J htr hJ.1 hr hτ]
  exact SameOrbit.trans J hro hso

/-- **The intermediate transversals cancel** (`thm:alternating-dominant-actions`). -/
theorem cBG_mul (hba : BASpec ba) (htr : TrSpec tr) (hJ : J.base.Valid) (g h : 𝓗) {r s : ℕ}
    (hr : r < 𝔱) (hs : s < 𝔱) (hrs : sameOrb tr J r s = true)
    (hrs₂ : sameOrb tr J r (τH hJ h s) = true)
    (hrs₃ : sameOrb tr J r (τH hJ g (τH hJ h s)) = true) :
    cBG ba tr J r (τH hJ h s) (τH hJ g (τH hJ h s)) g * cBG ba tr J r s (τH hJ h s) h =
      cBG ba tr J r s (τH hJ (g * h) s) ((g * h : 𝓗) : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) := by
  have h₂ := τH_lt hJ h hs
  have h₃ := τH_lt hJ g h₂
  apply Subtype.ext
  rw [Subgroup.coe_mul, τH_mul hJ g h hs,
    cBG_val hba htr hJ hr h₂ h₃ hrs₂ hrs₃ g.2 (τH_spec hJ g h₂),
    cBG_val hba htr hJ hr hs h₂ hrs hrs₂ h.2 (τH_spec hJ h hs),
    cBG_val hba htr hJ hr hs h₃ hrs hrs₃ (g * h).2 (by
      rw [Subgroup.coe_mul, map_mul_eq, τH_spec hJ h hs, τH_spec hJ g h₂]),
    Subgroup.coe_mul]
  exact cEl_mul hba htr hJ hr hs h₂ h₃ hrs hrs₂ hrs₃ g.2 h.2 (τH_spec hJ g h₂) (τH_spec hJ h hs)

theorem cBG_one (hba : BASpec ba) (htr : TrSpec tr) (hJ : J.base.Valid) {r s : ℕ}
    (hr : r < 𝔱) (hs : s < 𝔱) (hrs : sameOrb tr J r s = true) :
    cBG ba tr J r s (τH hJ (1 : 𝓗) s) ((1 : 𝓗) : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) = 1 := by
  apply Subtype.ext
  rw [τH_one, cBG_val hba htr hJ hr hs hs hrs hrs (1 : 𝓗).2 (by
      rw [Subgroup.coe_one, map_one_eq])]
  obtain ⟨-, hc⟩ := cEl_spec hba htr hJ hr hs hs hrs hrs (1 : 𝓗).2 (by
    rw [Subgroup.coe_one, map_one_eq])
  refine cEl_eq htr hJ hr hs hrs hc fun y => ?_
  simp

variable {piF : ∀ r, BG ba tr J r →* Equiv.Perm (Fin (rz (realInst ba tr J r)).1)}
  {muF : ∀ r, BG ba tr J r →* Matrix (Fin (rz (realInst ba tr J r)).2.1)
    (Fin (rz (realInst ba tr J r)).2.1) (ZMod 𝔭)}

omit [Fact (𝔭).Prime] in
/-- An entry of the alternating list is the data of an alternating block. -/
theorem altList_some {bits : List Bool} {s : ℕ} (hs : s < 𝔱) {b : AltBlockOut}
    (hb : (altList ba tr rz J bits).getD s none = some b) :
    bits.getD s false = true ∧ b = blockOutR ba tr rz J (repOf tr J s) s := by
  rw [altList_getD bits hs] at hb
  by_cases hbs : bits.getD s false = true
  · rw [hbs, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hb
    exact ⟨hbs, (Option.some.inj hb).symm⟩
  · simp only [Bool.not_eq_true] at hbs
    rw [hbs] at hb
    simp at hb

/-- Matrices on `⊕ A_s` agreeing on the copies of the alternating blocks are equal. -/
theorem matrix_ext_altList {bits : List Bool}
    {A B : Matrix (Fin (altTotal (altList ba tr rz J bits)))
      (Fin (altTotal (altList ba tr rz J bits))) (ZMod 𝔭)}
    (h : ∀ s < 𝔱, bits.getD s false = true →
      ∀ Y : Tens 𝔭 (rz (realInst ba tr J (repOf tr J s))).1
        (rz (realInst ba tr J (repOf tr J s))).2.1,
      A *ᵥ altEmbed (altList ba tr rz J bits) s Y = B *ᵥ altEmbed (altList ba tr rz J bits) s Y) :
    A = B :=
  matrix_ext_alt _ (length_altList bits) fun s hs b hb Y => by
    obtain ⟨hbs, rfl⟩ := altList_some hs hb
    exact h s hs hbs Y

/-- **The group law** (`thm:alternating-dominant-actions`). -/
theorem Rmat_mul (hba : BASpec ba) (htr : TrSpec tr) {c₀ C_star : ℕ} (hc₀ : 69 ≤ c₀)
    (hJ : J.Valid c₀ C_star) {bits : List Bool}
    (hbits : ∀ s < 𝔱, (bits.getD s false = true ↔ IsAltLocal 𝓗 𝔬 J.comp.1 s)) (g h : 𝓗) :
    Rmat piF muF hJ.1 (altList ba tr rz J bits) (g * h) =
      Rmat piF muF hJ.1 (altList ba tr rz J bits) g *
        Rmat piF muF hJ.1 (altList ba tr rz J bits) h := by
  refine matrix_ext_altList fun s hs hbs Y => ?_
  obtain ⟨h₂, hb₂, hrep₂, hr, hrs, hrs₂⟩ := alt_facts htr hc₀ hJ hbits h hs hbs
  obtain ⟨h₃, hb₃, hrep₃, -, -, hrs₃'⟩ := alt_facts htr hc₀ hJ hbits g h₂ hb₂
  obtain ⟨-, hbgh, hrepgh, -, -, -⟩ := alt_facts htr hc₀ hJ hbits (g * h) hs hbs
  rw [hrep₂] at hrs₃'
  rw [← Matrix.mulVec_mulVec, Rmat_mulVec hJ.1 bits h hs hbs hb₂ hrep₂ rfl Y,
    Rmat_mulVec hJ.1 bits g h₂ hb₂ hb₃ hrep₃ hrep₂ _,
    Rmat_mulVec hJ.1 bits (g * h) hs hbs hbgh hrepgh rfl Y, permTens_mul, ← map_mul, ← map_mul,
    cBG_mul hba htr hJ.1 g h hr hs hrs hrs₂ hrs₃', τH_mul hJ.1 g h hs]

theorem Rmat_one (hba : BASpec ba) (htr : TrSpec tr) {c₀ C_star : ℕ} (hc₀ : 69 ≤ c₀)
    (hJ : J.Valid c₀ C_star) {bits : List Bool}
    (hbits : ∀ s < 𝔱, (bits.getD s false = true ↔ IsAltLocal 𝓗 𝔬 J.comp.1 s)) :
    Rmat piF muF hJ.1 (altList ba tr rz J bits) 1 = 1 := by
  refine matrix_ext_altList fun s hs hbs Y => ?_
  obtain ⟨-, hb₁, hrep₁, hr, hrs, -⟩ := alt_facts htr hc₀ hJ hbits 1 hs hbs
  rw [Rmat_mulVec hJ.1 bits 1 hs hbs hb₁ hrep₁ rfl Y, cBG_one hba htr hJ.1 hr hs hrs, map_one, map_one, permTens_one, τH_one, Matrix.one_mulVec]

/-- **The assembled homomorphism** `R : H → GL(⊕ A_s)` (`thm:alternating-dominant-actions`). -/
noncomputable def RHom (hba : BASpec ba) (htr : TrSpec tr) {c₀ C_star : ℕ} (hc₀ : 69 ≤ c₀)
    (hJ : J.Valid c₀ C_star) (bits : List Bool)
    (hbits : ∀ s < 𝔱, (bits.getD s false = true ↔ IsAltLocal 𝓗 𝔬 J.comp.1 s)) :
    𝓗 →* Matrix (Fin (altTotal (altList ba tr rz J bits)))
      (Fin (altTotal (altList ba tr rz J bits))) (ZMod 𝔭) where
  toFun := Rmat piF muF hJ.1 (altList ba tr rz J bits)
  map_one' := Rmat_one hba htr hc₀ hJ hbits
  map_mul' := Rmat_mul hba htr hc₀ hJ hbits

end Hom

end GroupIso.W4AltDom
