import GroupIso.MatrixGroup.AltDom.ActMat
import GroupIso.MatrixGroup.AltReal.CTests

/-!
# `thm:alternating-dominant-actions`, item 2: the assembled action

`thm:alternating-dominant-actions`. For each representative `r`, let `π_r`, `μ_r` be the homomorphisms of the
realisation of `r`. The element `h ∈ H` maps the auxiliary copy of block `s` (with representative
`r`) to the copy of block `h s` by `perm(π_r c) ⊗ μ_r c`, where `c = cEl r s (h s) h` is the
representative-stabiliser element of `t_{hs}⁻¹ h t_s` (`Rmat`, `Rmat_mulVec`). The intermediate
transversals cancel (`cEl_mul`), so these matrices form a homomorphism `RHom` (`thm:alternating-dominant-actions`); on the generators of `H` they are the listed matrices `genMat` (`RHom_homOnMats`);
and they permute the axes and are equivariant with the transported presentations
(`RHom_assembled`, `thm:alternating-dominant-actions`).
-/

namespace GroupIso.W4AltDom

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Local
open GroupIso.MatrixGroup.W3AltDom
open LCLinks (IsLift)
open Matrix

/-- A repaired listed permutation reads off the decoded permutation. -/
theorem fixPerm_getD (a : ℕ) (l : List ℕ) (i : ℕ) (hi : i < a) :
    (fixPerm a l).getD i 0 = (MatrixGroup.decPerm a l ⟨i, hi⟩ : ℕ) := by
  unfold fixPerm
  split_ifs with h
  · obtain ⟨σ, hσ⟩ := permRep_of_isPerm h
    rw [W3AltDom.decPerm_eq' hσ]
    exact hσ.2 ⟨i, hi⟩
  · have hn : ¬ ∃ σ, PermRep a l σ := fun ⟨σ, hσ⟩ => h (isPerm_of_permRep hσ)
    unfold MatrixGroup.decPerm
    simp only [hn, ↓reduceDIte, Equiv.Perm.coe_one, id_eq]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range]

section Assemble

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

/-- The element `cEl r s s' x` of the block group of `r` (`1` outside it). -/
noncomputable def cBG (ba : LargeCompInst × ℕ → LC.BlockOut) (tr : PermGrp × ℕ × ℕ → TransOut × SLP)
    (J : AltDomInst) (r s s' : ℕ) (x : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) : BG ba tr J r := by
  classical
  exact if h : cEl ba tr J r s s' x ∈ BG ba tr J r then ⟨_, h⟩ else 1

theorem cBG_val (hba : BASpec ba) (htr : TrSpec tr) (hJ : J.base.Valid) {r s s' : ℕ}
    (hr : r < 𝔱) (hs : s < 𝔱) (hs' : s' < 𝔱) (hrs : sameOrb tr J r s = true)
    (hrs' : sameOrb tr J r s' = true) {x : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)} (hx : x ∈ 𝓗)
    (hxU : (FlagOut.U 𝔭 𝔡 𝔬 s).map (x : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) = FlagOut.U 𝔭 𝔡 𝔬 s') :
    (cBG ba tr J r s s' x : GLin (ZMod 𝔭) (Vec 𝔭 (dr J r))) = cEl ba tr J r s s' x := by
  unfold cBG
  rw [dite_eq_left_of_eq_true (eq_true (cEl_spec hba htr hJ hr hs hs' hrs hrs' hx hxU).1)]

variable [Fact (𝔭).Prime]

/-- The block permutation of `h ∈ H`, on indices. -/
noncomputable def τH (hJ : J.base.Valid) (h : 𝓗) (s : ℕ) : ℕ :=
  if hs : s < 𝔱 then (blkFun hJ.2 h ⟨s, hs⟩ : ℕ) else s

theorem τH_lt (hJ : J.base.Valid) (h : 𝓗) {s : ℕ} (hs : s < 𝔱) : τH hJ h s < 𝔱 := by
  unfold τH; rw [dite_eq_left_of_eq_true (eq_true hs)]; exact (blkFun hJ.2 h ⟨s, hs⟩).2

theorem τH_spec (hJ : J.base.Valid) (h : 𝓗) {s : ℕ} (hs : s < 𝔱) :
    (FlagOut.U 𝔭 𝔡 𝔬 s).map (((h : GLin (ZMod 𝔭) (Vec 𝔭 𝔡))) : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) =
      FlagOut.U 𝔭 𝔡 𝔬 (τH hJ h s) := by
  unfold τH; rw [dite_eq_left_of_eq_true (eq_true hs)]; exact blkFun_spec hJ.2 h ⟨s, hs⟩

theorem τH_eq (hJ : J.base.Valid) (h : 𝓗) {s s' : ℕ} (hs : s < 𝔱) (hs' : s' < 𝔱)
    (hU : (FlagOut.U 𝔭 𝔡 𝔬 s).map (((h : GLin (ZMod 𝔭) (Vec 𝔭 𝔡))) :
      Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) = FlagOut.U 𝔭 𝔡 𝔬 s') : τH hJ h s = s' := by
  unfold τH; rw [dite_eq_left_of_eq_true (eq_true hs), blkFun_eq hJ.2 h ⟨s, hs⟩ ⟨s', hs'⟩ hU]

theorem τH_mul (hJ : J.base.Valid) (g h : 𝓗) {s : ℕ} (hs : s < 𝔱) :
    τH hJ (g * h) s = τH hJ g (τH hJ h s) :=
  τH_eq hJ (g * h) hs (τH_lt hJ g (τH_lt hJ h hs)) (by
    rw [Subgroup.coe_mul, map_mul_eq, τH_spec hJ h hs, τH_spec hJ g (τH_lt hJ h hs)])

theorem τH_one (hJ : J.base.Valid) (s : ℕ) : τH hJ 1 s = s := by
  unfold τH
  split_ifs with hs
  · rw [blkFun_one]
  · rfl

variable (piF : ∀ r, BG ba tr J r →* Equiv.Perm (Fin (rz (realInst ba tr J r)).1))
  (muF : ∀ r, BG ba tr J r →* Matrix (Fin (rz (realInst ba tr J r)).2.1)
    (Fin (rz (realInst ba tr J r)).2.1) (ZMod 𝔭))

/-- The letter permutation of the copy of `s` (representative `R`) under `x`, on indices. -/
noncomputable def σFun (R s s' : ℕ) (x : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) (l : ℕ) : ℕ :=
  if hl : l < (rz (realInst ba tr J R)).1 then (piF R (cBG ba tr J R s s' x) ⟨l, hl⟩ : ℕ) else l

/-- The multiplicity matrix of the copy of `s` (representative `R`) under `x`, on indices. -/
noncomputable def μFun (R s s' : ℕ) (x : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) (k k' : ℕ) : ZMod 𝔭 :=
  if hk : k < (rz (realInst ba tr J R)).2.1 ∧ k' < (rz (realInst ba tr J R)).2.1 then
    muF R (cBG ba tr J R s s' x) ⟨k, hk.1⟩ ⟨k', hk.2⟩ else 0

/-- **The matrix of `h ∈ H` on `⊕ A_s`** (`thm:alternating-dominant-actions`). -/
noncomputable def Rmat (hJ : J.base.Valid) (alt : List (Option AltBlockOut)) (h : 𝓗) :
    Matrix (Fin (altTotal alt)) (Fin (altTotal alt)) (ZMod 𝔭) :=
  Matrix.of fun i i' => entF 𝔭 alt 𝔱 (τH hJ h)
    (fun s => σFun piF (repOf tr J s) s (τH hJ h s) h)
    (fun s => μFun muF (repOf tr J s) s (τH hJ h s) h) i i'

variable {piF muF}

omit [Fact (𝔭).Prime] in
/-- The alternating blocks are listed with the data of their representatives. -/
theorem altList_getD (bits : List Bool) {s : ℕ} (hs : s < 𝔱) :
    (altList ba tr rz J bits).getD s none =
      if bits.getD s false then some (blockOutR ba tr rz J (repOf tr J s) s) else none := by
  unfold altList
  rw [FqLA.getD_map_range _ _ _ hs]

omit [Fact (𝔭).Prime] in
theorem length_altList (bits : List Bool) : (altList ba tr rz J bits).length = 𝔱 := by
  simp [altList]

/-- **The matrix of `h` on the copy of an alternating block.** -/
theorem Rmat_mulVec (hJ : J.base.Valid) (bits : List Bool) (h : 𝓗) {s : ℕ} (hs : s < 𝔱)
    (hbs : bits.getD s false = true) (hbt : bits.getD (τH hJ h s) false = true)
    (hrep : repOf tr J (τH hJ h s) = repOf tr J s) {r : ℕ} (hr : repOf tr J s = r)
    (Y : Tens 𝔭 (rz (realInst ba tr J r)).1 (rz (realInst ba tr J r)).2.1) :
    Rmat piF muF hJ (altList ba tr rz J bits) h *ᵥ altEmbed (altList ba tr rz J bits) s Y =
      altEmbed (altList ba tr rz J bits) (τH hJ h s)
        (permTens (piF r (cBG ba tr J r s (τH hJ h s) h))
          (muF r (cBG ba tr J r s (τH hJ h s) h)) Y) := by
  subst hr
  have hb := altList_getD (ba := ba) (tr := tr) (rz := rz) (J := J) bits hs
  rw [hbs, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hb
  have hb' := altList_getD (ba := ba) (tr := tr) (rz := rz) (J := J) bits (τH_lt hJ h hs)
  rw [hbt, ite_eq_left_of_eq_true _ _ (eq_true rfl), hrep] at hb'
  exact entF_mulVec _ hs hb hb' _ _ (fun l hl => by simp only [σFun, hl, ↓reduceDIte])
    (fun k k' hk hk' => by simp only [μFun, hk, hk', and_self, ↓reduceDIte]) Y

end Assemble

end GroupIso.W4AltDom
