import GroupIso.MatrixGroup.AltDom.ActHom

/-!
# `thm:alternating-dominant-actions`, item 2: the listed matrices and the assembled presentation

`thm:alternating-dominant-actions`.

* `decMat_genMat`, `RHom_homOnMats`: on the generators of `H`, the assembled homomorphism is given
  by the listed matrices `genMat`: the letter permutations and multiplicity matrices listed by the
  realisation of the representative for the element `t_{gs}⁻¹ g t_s`.
* `RHom_assembled`: the assembled homomorphism maps the copy of `s` to the copy of `h s`,
  permuting the axes `F_p e_j ⊗ M`, preserving `P_aug ⊗ M`, and intertwining the transported
  presentations modulo `L` (`thm:alternating-dominant-actions`).
-/

namespace GroupIso.W4AltDom

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Local
open GroupIso.MatrixGroup.W3AltDom
open LCLinks (IsLift)
open Matrix

/-- Decoding a list of listed permutations, with the identity as default. -/
theorem getD_map_decPerm (a : ℕ) (l : List (List ℕ)) (i : ℕ) :
    (l.map (MatrixGroup.decPerm a)).getD i 1 = MatrixGroup.decPerm a (l.getD i []) := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    unfold MatrixGroup.decPerm
    split_ifs with h
    · obtain ⟨σ, hσ⟩ := h
      have ha : a = 0 := by have := hσ.1; simp at this; omega
      subst ha
      exact Subsingleton.elim _ _
    · rfl

section Spec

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

/-- The listed matrix of a generator decodes to `entF`. -/
theorem decMat_genMat (alt : List (Option AltBlockOut)) (j : ℕ) :
    decMat (decFp 𝔭) (altTotal alt) (altTotal alt) (genMat ba tr rz J alt j) =
      Matrix.of fun i i' : Fin (altTotal alt) => entF 𝔭 alt 𝔱 (imgB J (J.base.base.gens.getD j []))
        (fun s l => (fixPerm (aA alt s) (piC ba tr rz J j s)).getD l 0)
        (fun s k k' => (velt ((muC ba tr rz J j s).getD k []) k' : ZMod 𝔭)) i i' := by
  ext i i'
  have hT : altTotal alt = offA alt alt.length := altTotal_eq alt
  have := decMat_rMatL (p := 𝔭) alt 𝔱 (offA alt alt.length) (imgB J (J.base.base.gens.getD j []))
    (piC ba tr rz J j) (muC ba tr rz J j) ⟨i, hT ▸ i.2⟩ ⟨i', hT ▸ i'.2⟩
  exact this

variable {piF : ∀ r, BG ba tr J r →* Equiv.Perm (Fin (rz (realInst ba tr J r)).1)}
  {muF : ∀ r, BG ba tr J r →* Matrix (Fin (rz (realInst ba tr J r)).2.1)
    (Fin (rz (realInst ba tr J r)).2.1) (ZMod 𝔭)}

/-- The hypotheses on the family of realisation homomorphisms. -/
def FamOK (ba : LargeCompInst × ℕ → LC.BlockOut) (tr : PermGrp × ℕ × ℕ → TransOut × SLP)
    (rz : AltRealInst → AltRealOut) (J : AltDomInst)
    (piF : ∀ r, BG ba tr J r →* Equiv.Perm (Fin (rz (realInst ba tr J r)).1))
    (muF : ∀ r, BG ba tr J r →* Matrix (Fin (rz (realInst ba tr J r)).2.1)
      (Fin (rz (realInst ba tr J r)).2.1) (ZMod 𝔭)) : Prop :=
  ∀ r < 𝔱, IsAltLocal 𝓗 𝔬 J.comp.1 r →
    HomOnMats (realGens ba tr J r) ((rz (realInst ba tr J r)).2.2.2.2.1.map
      (MatrixGroup.decPerm (rz (realInst ba tr J r)).1)) (piF r) ∧
    HomOnMats (realGens ba tr J r) ((rz (realInst ba tr J r)).2.2.2.2.2.map
      (decMatP 𝔭 (rz (realInst ba tr J r)).2.1)) (muF r) ∧
    DeletedPresentation ⊥ ⊤ (BG ba tr J r) (rz (realInst ba tr J r)).1
      (rz (realInst ba tr J r)).2.1 (tensLin 𝔭 (dr J r) (rz (realInst ba tr J r)).1
        (rz (realInst ba tr J r)).2.1 (rz (realInst ba tr J r)).2.2.2.1) (piF r) (muF r) ∧
    Nat.card (MonoidHom.mrange (muF r)) ≤ 𝔭 ^ (5 * dr J r)

/-- **On the generators of `H`, the assembled homomorphism is the listed matrices.** -/
theorem RHom_homOnMats (hba : BASpec ba) (htr : TrSpec tr) {c₀ C_star : ℕ} (hc₀ : 69 ≤ c₀)
    (hJ : J.Valid c₀ C_star) {bits : List Bool}
    (hbits : ∀ s < 𝔱, (bits.getD s false = true ↔ IsAltLocal 𝓗 𝔬 J.comp.1 s))
    (hfam : FamOK ba tr rz J piF muF) :
    HomOnMats J.base.base.gens (((List.range J.base.base.gens.length).map
        (genMat ba tr rz J (altList ba tr rz J bits))).map
          (decMat (decFp 𝔭) (altTotal (altList ba tr rz J bits))
            (altTotal (altList ba tr rz J bits))))
      (RHom (piF := piF) (muF := muF) hba htr hc₀ hJ bits hbits) := by
  intro j hj g hg
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_map,
    List.getElem_range, decMat_genMat]
  show Rmat piF muF hJ.1 (altList ba tr rz J bits) g = _
  have hgl : IsLift 𝔭 𝔡 J.base.base.gens[j] (g : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) := hg.symm
  have hgj : J.base.base.gens.getD j [] = J.base.base.gens[j] := List.getD_eq_getElem _ _ hj
  refine matrix_ext_altList fun s hs hbs Y => ?_
  obtain ⟨hτ, hbτ, hrep, hr, hrs, hrsτ⟩ := alt_facts htr hc₀ hJ hbits g hs hbs
  have hrep' := hJ.1.2
  -- the image block listed for the generator
  have himg : imgB J (J.base.base.gens.getD j []) s = τH hJ.1 g s := by
    have hrep := blkPerm_rep hJ.1.2 (M := J.base.base.gens.getD j []) g (by rw [hgj]; exact hgl)
    have := hrep.2 ⟨s, hs⟩
    rw [blkPerm, List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map,
      List.getElem_range, blkPermHom_apply] at this
    unfold τH
    rw [dite_eq_left_of_eq_true (eq_true hs)]
    exact this
  rw [Rmat_mulVec hJ.1 bits g hs hbs hbτ hrep rfl Y]
  -- the listed element of the representative's block group
  have haltr : IsAltLocal 𝓗 𝔬 J.comp.1 (repOf tr J s) := by
    obtain ⟨sg, hsg, hsgU⟩ := (repOf_spec J htr hJ.1 hs).2.2.symm
    exact isAltLocal_of_map hc₀ hJ hsg hs hr hsgU ((hbits s hs).1 hbs)
  obtain ⟨hπ, hμ, -⟩ := hfam (repOf tr J s) hr haltr
  obtain ⟨hlt, hget⟩ := realGens_getD_gen ba tr J hs hrs hj (r := repOf tr J s)
  have himg' : imgB J J.base.base.gens[j] s = τH hJ.1 g s := by rw [← hgj]; exact himg
  rw [himg'] at hget
  have hx : (((cBG ba tr J (repOf tr J s) s (τH hJ.1 g s) g : BG ba tr J (repOf tr J s)) :
      GLin (ZMod 𝔭) (Vec 𝔭 (dr J (repOf tr J s)))) :
        Vec 𝔭 (dr J (repOf tr J s)) →ₗ[ZMod 𝔭] Vec 𝔭 (dr J (repOf tr J s))) =
      matLin 𝔭 (dr J (repOf tr J s))
        (realGens ba tr J (repOf tr J s))[cIdx ba tr J (repOf tr J s) s j] := by
    rw [← List.getD_eq_getElem _ [] hlt, hget, cBG_val hba htr hJ.1 hr hs hτ hrs hrsτ g.2
      (τH_spec hJ.1 g hs), matLin_blkMat2 hba htr hJ.1 hr hs hτ hrs hrsτ g.2 (τH_spec hJ.1 g hs)
      hgl]
  have hπx := hπ _ hlt _ hx
  have hμx := hμ _ hlt _ hx
  rw [getD_map_decPerm] at hπx
  have hb := altList_getD (ba := ba) (tr := tr) (rz := rz) (J := J) bits hs
  rw [hbs, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hb
  have hb' := altList_getD (ba := ba) (tr := tr) (rz := rz) (J := J) bits hτ
  rw [hbτ, ite_eq_left_of_eq_true _ _ (eq_true rfl), hrep, ← himg] at hb'
  rw [← himg]
  refine (entF_mulVec _ hs hb hb' _ _ (fun l hl => ?_) (fun k k' hk hk' => ?_) Y).symm
  · rw [aA_of_some _ hb]
    refine (fixPerm_getD _ _ _ hl).trans ?_
    show ((MatrixGroup.decPerm (rz (realInst ba tr J (repOf tr J s))).1 ((rz (realInst ba tr J (repOf tr J s))).2.2.2.2.1.getD
      (cIdx ba tr J (repOf tr J s) s j) [])) ⟨l, hl⟩ : ℕ) = _
    rw [← hπx, himg]
  · show (velt ((muC ba tr rz J j s).getD k []) k' : ZMod 𝔭) = _
    rw [himg]
    unfold muC
    split_ifs with hlen
    · rw [List.getD_eq_getElem _ _ hlen]
      rw [List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map] at hμx
      rw [hμx]
      rfl
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hμx
      rw [hμx]
      exact congrFun (congrFun (idMatL_dec (p := 𝔭) (rz (realInst ba tr J (repOf tr J s))).2.1)
        ⟨k, hk⟩) ⟨k', hk'⟩

/-- **The assembled presentation** (`thm:alternating-dominant-actions`): `R h` maps the copy of `s` to the copy of
`s' = h s`, carrying the axis of a letter `j` to the axis of `σ j`, preserving `P_aug ⊗ M`, and
intertwining the transported presentations modulo `L_{s'}`. -/
theorem RHom_assembled (hba : BASpec ba) (htr : TrSpec tr) {c₀ C_star : ℕ} (hc₀ : 69 ≤ c₀)
    (hJ : J.Valid c₀ C_star) {bits : List Bool}
    (hbits : ∀ s < 𝔱, (bits.getD s false = true ↔ IsAltLocal 𝓗 𝔬 J.comp.1 s))
    (hfam : FamOK ba tr rz J piF muF) (h : 𝓗) (s s' : ℕ) (b b' : AltBlockOut)
    (hb : (altList ba tr rz J bits).getD s none = some b)
    (hb' : (altList ba tr rz J bits).getD s' none = some b')
    (hU : (FlagOut.U 𝔭 𝔡 𝔬 s).map ((h : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡) =
      FlagOut.U 𝔭 𝔡 𝔬 s') :
    ∃ σ : Fin b.1 → Fin b'.1, ∀ Y : Tens 𝔭 b.1 b.2.1, ∃ Y' : Tens 𝔭 b'.1 b'.2.1,
      RHom (piF := piF) (muF := muF) hba htr hc₀ hJ bits hbits h *ᵥ
          altEmbed (altList ba tr rz J bits) s Y = altEmbed (altList ba tr rz J bits) s' Y' ∧
      (∀ j, (∀ j₀, j₀ ≠ j → Y j₀ = 0) → ∀ j₀, j₀ ≠ σ j → Y' j₀ = 0) ∧
      (InAug Y → InAug Y' ∧
        ((h : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡)
          (tensLin 𝔭 𝔡 b.1 b.2.1 b.2.2.1 Y) - tensLin 𝔭 𝔡 b'.1 b'.2.1 b'.2.2.1 Y' ∈
            FlagOut.L 𝔭 𝔡 𝔬 s') := by
  have hs : s < 𝔱 := length_altList (ba := ba) (tr := tr) (rz := rz) (J := J) bits ▸
    lt_length_of_some _ hb
  have hs' : s' < 𝔱 := length_altList (ba := ba) (tr := tr) (rz := rz) (J := J) bits ▸
    lt_length_of_some _ hb'
  obtain ⟨hbs, rfl⟩ := altList_some hs hb
  obtain ⟨-, hb'eq⟩ := altList_some hs' hb'
  have hτs : τH hJ.1 h s = s' := τH_eq hJ.1 h hs hs' hU
  obtain ⟨-, hbτ, hrep, hr, hrs, hrsτ⟩ := alt_facts htr hc₀ hJ hbits h hs hbs
  rw [hτs] at hbτ hrep hrsτ
  rw [hrep] at hb'eq
  subst hb'eq
  have haltr : IsAltLocal 𝓗 𝔬 J.comp.1 (repOf tr J s) := by
    obtain ⟨sg, hsg, hsgU⟩ := (repOf_spec J htr hJ.1 hs).2.2.symm
    exact isAltLocal_of_map hc₀ hJ hsg hs hr hsgU ((hbits s hs).1 hbs)
  obtain ⟨-, -, hDP, -⟩ := hfam (repOf tr J s) hr haltr
  dsimp only [blockOutR]
  refine ⟨fun jl => piF (repOf tr J s) (cBG ba tr J (repOf tr J s) s s' h) jl, fun Y => ?_⟩
  refine ⟨permTens (piF (repOf tr J s) (cBG ba tr J (repOf tr J s) s s' h))
    (muF (repOf tr J s) (cBG ba tr J (repOf tr J s) s s' h)) Y, ?_, ?_, fun hY => ⟨?_, ?_⟩⟩
  · have e := Rmat_mulVec (piF := piF) (muF := muF) hJ.1 bits h hs hbs
      (by rw [hτs]; exact hbτ) (by rw [hτs]; exact hrep) rfl Y
    rw [hτs] at e
    exact e
  · intro j hj j₀ hj₀
    funext k
    have hz : Y ((piF (repOf tr J s) (cBG ba tr J (repOf tr J s) s s' h)).symm j₀) = 0 :=
      hj _ (fun he => hj₀ (by rw [← he]; exact (Equiv.apply_symm_apply _ _).symm))
    exact (congrArg (fun v => (muF (repOf tr J s) (cBG ba tr J (repOf tr J s) s s' h) *ᵥ v) k)
      hz).trans (by rw [Matrix.mulVec_zero]; rfl)
  · exact inAug_permTens _ _ hY
  · have hval := cBG_val hba htr hJ.1 hr hs hs' hrs hrsτ h.2 hU
    have heq := hDP.equiv (cBG ba tr J (repOf tr J s) s s' h) Y hY
    rw [Submodule.mem_bot, sub_eq_zero, hval] at heq
    have hc := (cEl_spec hba htr hJ.1 hr hs hs' hrs hrsτ h.2 hU).2
      (tensLin 𝔭 (dr J (repOf tr J s)) _ _ (rz (realInst ba tr J (repOf tr J s))).2.2.2.1 Y)
    show ((h : GLin (ZMod 𝔭) (Vec 𝔭 𝔡)) : Vec 𝔭 𝔡 →ₗ[ZMod 𝔭] Vec 𝔭 𝔡)
      (tensLin 𝔭 𝔡 (rz (realInst ba tr J (repOf tr J s))).1 (rz (realInst ba tr J (repOf tr J s))).2.1
        (ambMat 𝔭 𝔡 (basOfR tr J (repOf tr J s) s) (dr J (repOf tr J s))
          ((rz (realInst ba tr J (repOf tr J s))).1 * (rz (realInst ba tr J (repOf tr J s))).2.1)
          (rz (realInst ba tr J (repOf tr J s))).2.2.2.1) Y) -
      tensLin 𝔭 𝔡 (rz (realInst ba tr J (repOf tr J s))).1 (rz (realInst ba tr J (repOf tr J s))).2.1
        (ambMat 𝔭 𝔡 (basOfR tr J (repOf tr J s) s') (dr J (repOf tr J s))
          ((rz (realInst ba tr J (repOf tr J s))).1 * (rz (realInst ba tr J (repOf tr J s))).2.1)
          (rz (realInst ba tr J (repOf tr J s))).2.2.2.1)
        (permTens (piF (repOf tr J s) (cBG ba tr J (repOf tr J s) s s' h))
          (muF (repOf tr J s) (cBG ba tr J (repOf tr J s) s s' h)) Y) ∈ FlagOut.L 𝔭 𝔡 𝔬 s'
    rw [tensLin_ambMat (p := 𝔭) (d := 𝔡) (length_basOfR tr J _ s) _ _,
      tensLin_ambMat (p := 𝔭) (d := 𝔡) (length_basOfR tr J _ s') _ _, ← heq]
    exact hc

end Spec

end GroupIso.W4AltDom
