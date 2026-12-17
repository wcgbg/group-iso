import GroupIso.MatrixGroup.AltDom.ActDefs
import GroupIso.MatrixGroup.LC.LocalBlkSpec

/-!
# `thm:alternating-dominant-actions`, item 2: orbits and transversals

`thm:alternating-dominant-actions` ("choose original group words `t_i` carrying a fixed representative block to
its `i`th block"), with the point transporter of `struct:permutation-operations` (`prelim:permutation-model`, `Cited.sims71_transporter`) on `H` acting on `F_p^d ⊔ blocks` (`app:matrix-operations`).

* `TrSpec`: the specification of the transporter parameter.
* `sameOrb_iff`, `trMat_spec`: the transporter decides whether two blocks lie in one orbit, and
  its word, evaluated on the generators of `H`, lists an element carrying the first block to the
  second.
* `repOf_spec`, `repOf_eq`: the representative of the orbit of a block lies in its orbit and
  depends only on the orbit.
-/

namespace GroupIso.W4AltDom

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Local
open LCLinks (IsLift matOpsF normF matOpsF_evalL_spec isLift_normF matGroup_eq_closure
  forall₂_mem_left vecPermL_rep)

/-- The specification of a point transporter (`Cited.sims71_transporter`). -/
def TrSpec (tr : PermGrp × ℕ × ℕ → TransOut × SLP) : Prop :=
  ∀ (I : PermGrp) (u v : ℕ) (hu : u < I.m) (hv : v < I.m), I.Valid →
    I.TransSpec ⟨u, hu⟩ ⟨v, hv⟩ (tr (I, u, v))

section Setup

variable {p : ℕ} [Fact p.Prime] {d budget : ℕ} (hb : p ^ d ≤ budget)
  {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut} (hS : FlagOut.Spec p d o H)

/-- `H` acting faithfully on `F_p^d ⊔ blocks`. -/
noncomputable def phiH : H →* Equiv.Perm (Fin ((allVecs p d budget).length + FlagOut.t o)) :=
  (pairHomN hb).comp (H.subtype.prod (blkPermHom hS))

theorem phiH_natAdd (k : H) (s : Fin (FlagOut.t o)) :
    phiH hb hS k (Fin.natAdd _ s) = Fin.natAdd _ (blkFun hS k s) := by
  simp only [phiH, pairHomN, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_prodMap,
    Prod.map, sumPermHom_right, MonoidHom.id_apply, MonoidHom.prod_apply]
  rfl

end Setup

section Trans

variable (J : AltDomInst)

/-- **The generators of `H` on `F_p^d ⊔ blocks`**: the generators of `stabGrp` list the images
under `phiH` of elements of `H` lifting the listed generators, and these generate `H`. -/
theorem stabGrp_gens (hJ : J.base.Valid) :
    ∃ (_ : Fact J.base.base.p.Prime) (esK : List J.base.base.H),
      List.Forall₂ (fun M (k : J.base.base.H) => IsLift J.base.base.p J.base.base.d M k)
        J.base.base.gens esK ∧
      Subgroup.closure {k | k ∈ esK} = ⊤ ∧
      List.Forall₂ (PermRep ((allVecs J.base.base.p J.base.base.d J.base.base.budget).length +
        FlagOut.t J.base.flag)) (stabGrp J.base).gens (esK.map (phiH hJ.1.budget hJ.2)) := by
  obtain ⟨hV, hS⟩ := hJ
  have : Fact J.base.base.p.Prime := ⟨hV.prime⟩
  have hb : J.base.base.p ^ J.base.base.d ≤ J.base.base.budget := hV.budget
  have hgu : ∀ M ∈ J.base.base.gens, ∃ g : GLin (ZMod J.base.base.p) (Vec J.base.base.p
      J.base.base.d), IsLift J.base.base.p J.base.base.d M g := fun M hM =>
    exists_isLift_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hV.gens M hM).2)
  obtain ⟨es0, hes0⟩ := exists_forall₂_isLift hgu
  have hG0 : J.base.base.H = Subgroup.closure {e | e ∈ es0} := matGroup_eq_closure hes0
  have hH : ∀ e ∈ es0, e ∈ J.base.base.H := fun e he => by
    rw [hG0]; exact Subgroup.subset_closure he
  set esK : List J.base.base.H := es0.pmap Subtype.mk hH
  have hesK : List.Forall₂ (fun M (k : J.base.base.H) => IsLift J.base.base.p J.base.base.d M k)
      J.base.base.gens esK := forall₂_pmap hes0 hH
  have hval : esK.map Subtype.val = es0 := map_val_pmap es0 hH
  refine ⟨this, esK, hesK, ?_, ?_⟩
  · apply Subgroup.map_injective J.base.base.H.subtype_injective
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    conv_rhs => rw [hG0]
    rw [← hval]
    congr 1
    ext g
    simp
  · show List.Forall₂ _ (stabGensL J.base.base.p J.base.base.d J.base.base.budget J.base.flag
      J.base.base.gens) _
    exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (hesK.imp fun M k hMk => pairL_rep (vecPermL_rep hb hMk) (blkPerm_rep hS k hMk)))

/-- The specification of the transporter on the blocks `r`, `s`. -/
theorem trAns_spec {tr : PermGrp × ℕ × ℕ → TransOut × SLP} (htr : TrSpec tr)
    (hJ : J.base.Valid) {r s : ℕ} (hr : r < FlagOut.t J.base.flag)
    (hs : s < FlagOut.t J.base.flag) :
    ∃ (_ : Fact J.base.base.p.Prime),
      ((trAns tr J r s).1 = none →
        ∀ h ∈ J.base.base.H, (FlagOut.U J.base.base.p J.base.base.d J.base.flag r).map
          (h : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p] Vec J.base.base.p
            J.base.base.d) ≠ FlagOut.U J.base.base.p J.base.base.d J.base.flag s) ∧
      (∀ w gs, (trAns tr J r s).1 = some (w, gs) →
        ∃ T : GLin (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d),
          T ∈ J.base.base.H ∧ IsLift J.base.base.p J.base.base.d (trMat tr J r s) T ∧
          (FlagOut.U J.base.base.p J.base.base.d J.base.flag r).map
            (T : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p]
              Vec J.base.base.p J.base.base.d) = FlagOut.U J.base.base.p J.base.base.d
                J.base.flag s) := by
  obtain ⟨hF, esK, hesK, htop, hgens⟩ := stabGrp_gens J hJ
  refine ⟨hF, ?_⟩
  have hvalid : (stabGrp J.base).Valid := fun l hl => by
    obtain ⟨σ, -, hσ⟩ := forall₂_mem_left hgens hl
    exact ⟨σ, hσ⟩
  set M := (allVecs J.base.base.p J.base.base.d J.base.base.budget).length + FlagOut.t J.base.flag with hM
  have hru : bpt J r < M := by show _ + r < _ + FlagOut.t J.base.flag; omega
  have hsu : bpt J s < M := by show _ + s < _ + FlagOut.t J.base.flag; omega
  have hspec := htr (stabGrp J.base) (bpt J r) (bpt J s) hru hsu hvalid
  have hG : genGroup M (stabGrp J.base).gens = (phiH hJ.1.budget hJ.2).range := by
    rw [genGroup_eq_map (phiH hJ.1.budget hJ.2) hgens, htop, ← MonoidHom.range_eq_map]
  have hrpt : (⟨bpt J r, hru⟩ : Fin M) = Fin.natAdd _ ⟨r, hr⟩ := Fin.ext rfl
  have hspt : (⟨bpt J s, hsu⟩ : Fin M) = Fin.natAdd _ ⟨s, hs⟩ := Fin.ext rfl
  -- an element of `H` maps the point of `r` to that of `s` iff it maps `U_r` onto `U_s`
  have hmove : ∀ k : J.base.base.H, (phiH hJ.1.budget hJ.2) k ⟨bpt J r, hru⟩ = ⟨bpt J s, hsu⟩ ↔
      (FlagOut.U J.base.base.p J.base.base.d J.base.flag r).map ((k : GLin (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d)) :
        Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p] Vec J.base.base.p J.base.base.d) = FlagOut.U J.base.base.p J.base.base.d J.base.flag s := by
    intro k
    rw [hrpt, hspt, phiH_natAdd]
    constructor
    · intro h
      have h1 : ((blkFun hJ.2 k ⟨r, hr⟩ : Fin _) : ℕ) = s := by
        have := congrArg Fin.val h
        simpa [Fin.natAdd] using this
      have h2 := blkFun_spec hJ.2 k ⟨r, hr⟩
      rw [h1] at h2
      exact h2
    · intro h
      rw [blkFun_eq hJ.2 k ⟨r, hr⟩ ⟨s, hs⟩ h]
  refine ⟨fun hnone h hh hU => ?_, fun w gs hsome => ?_⟩
  · obtain ⟨hT, -⟩ := hspec
    unfold trAns at hnone
    rw [hnone] at hT
    have hmem : (phiH hJ.1.budget hJ.2) ⟨h, hh⟩ ∈ genGroup M (stabGrp J.base).gens := hG ▸ ⟨⟨h, hh⟩, rfl⟩
    exact hT ((phiH hJ.1.budget hJ.2) ⟨h, hh⟩) hmem ((hmove ⟨h, hh⟩).2 hU)
  · obtain ⟨hT, hP⟩ := hspec
    unfold trAns at hsome
    rw [hsome] at hT
    have hT' : TransOutSpec (m := M) (genGroup M (stabGrp J.base).gens)
        {g | g ⟨bpt J r, hru⟩ = ⟨bpt J s, hsu⟩} (some (w, gs)) := hT
    have hP' : PermSLP M (stabGrp J.base).gens (tr (stabGrp J.base, bpt J r, bpt J s)).2
        (w :: gs) := hP w gs hsome
    obtain ⟨w', hw', -, hw'T, -⟩ := hT'
    obtain ⟨-, hs', hhs, heval⟩ := hP'
    rw [map_decPerm_of_forall₂ hgens, SLP.eval_map] at heval
    obtain ⟨w'', rest, rfl, hw''⟩ : ∃ w'' rest, hs' = w'' :: rest ∧ PermRep _ w w'' := by
      cases hhs with
      | cons hab _ => exact ⟨_, _, rfl, hab⟩
    rw [← hw'.unique hw''] at heval
    obtain ⟨k, rest', hk, hφk, -⟩ : ∃ k rest', (tr (stabGrp J.base, bpt J r, bpt J s)).2.eval esK =
        k :: rest' ∧ (phiH hJ.1.budget hJ.2) k = w' ∧ rest'.map (phiH hJ.1.budget hJ.2) = rest := by
      cases hev : (tr (stabGrp J.base, bpt J r, bpt J s)).2.eval esK with
      | nil => rw [hev] at heval; simp at heval
      | cons k rest' =>
        rw [hev, List.map_cons] at heval
        exact ⟨k, rest', rfl, (List.cons.inj heval).1, (List.cons.inj heval).2⟩
    have hes : (tr (stabGrp J.base, bpt J r, bpt J s)).2.eval (esK.map Subtype.val) =
        ((tr (stabGrp J.base, bpt J r, bpt J s)).2.eval esK).map Subtype.val :=
      SLP.eval_map J.base.base.H.subtype esK _
    have hraw' : List.Forall₂ (IsLift J.base.base.p J.base.base.d)
        (matOpsF.evalL (J.base.base.p, J.base.base.d) J.base.base.gens (tr (stabGrp J.base, bpt J r, bpt J s)).2)
        (((tr (stabGrp J.base, bpt J r, bpt J s)).2.eval esK).map Subtype.val) := by
      rw [← hes]
      have hg' : List.Forall₂ (IsLift J.base.base.p J.base.base.d) J.base.base.gens (esK.map Subtype.val) := by
        rw [List.forall₂_map_right_iff]; exact hesK
      exact matOpsF_evalL_spec hg' _
    rw [hk, List.map_cons] at hraw'
    obtain ⟨X, Xs, hXs, hX⟩ : ∃ X Xs, matOpsF.evalL (J.base.base.p, J.base.base.d) J.base.base.gens
        (tr (stabGrp J.base, bpt J r, bpt J s)).2 = X :: Xs ∧ IsLift J.base.base.p J.base.base.d X k := by
      generalize matOpsF.evalL (J.base.base.p, J.base.base.d) J.base.base.gens
        (tr (stabGrp J.base, bpt J r, bpt J s)).2 = E at hraw' ⊢
      cases hraw' with
      | cons hab _ => exact ⟨_, _, rfl, hab⟩
    refine ⟨k, k.2, ?_, (hmove k).1 (by rw [hφk]; exact hw'T)⟩
    show IsLift J.base.base.p J.base.base.d (normF J.base.base.p J.base.base.d ((matOpsF.evalL (J.base.base.p, J.base.base.d) J.base.base.gens
      (trAns tr J r s).2).getD 0 [])) k
    unfold trAns
    rw [hXs]
    exact isLift_normF hX

/-- **The orbit test**: `sameOrb r s` holds iff an element of `H` maps `U_r` onto `U_s`. -/
theorem sameOrb_iff {tr : PermGrp × ℕ × ℕ → TransOut × SLP} (htr : TrSpec tr)
    (hJ : J.base.Valid) {r s : ℕ} (hr : r < FlagOut.t J.base.flag)
    (hs : s < FlagOut.t J.base.flag) :
    sameOrb tr J r s = true ↔ ∃ h ∈ J.base.base.H,
      (FlagOut.U J.base.base.p J.base.base.d J.base.flag r).map
        (h : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p] Vec J.base.base.p
          J.base.base.d) = FlagOut.U J.base.base.p J.base.base.d J.base.flag s := by
  obtain ⟨_, h1, h2⟩ := trAns_spec J htr hJ hr hs
  unfold sameOrb
  constructor
  · intro h
    cases hx : (trAns tr J r s).1 with
    | none => rw [hx] at h; exact absurd h (by simp)
    | some ws =>
      obtain ⟨T, hT, -, hU⟩ := h2 ws.1 ws.2 hx
      exact ⟨T, hT, hU⟩
  · rintro ⟨h, hh, hU⟩
    cases hx : (trAns tr J r s).1 with
    | none => exact absurd hU (h1 hx h hh)
    | some _ => rfl

/-- **The transversal matrix** of blocks in one orbit lists an element of `H` carrying the first
block to the second. -/
theorem trMat_spec {tr : PermGrp × ℕ × ℕ → TransOut × SLP} (htr : TrSpec tr)
    (hJ : J.base.Valid) {r s : ℕ} (hr : r < FlagOut.t J.base.flag)
    (hs : s < FlagOut.t J.base.flag) (hrs : sameOrb tr J r s = true) :
    ∃ T : GLin (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d),
      T ∈ J.base.base.H ∧ IsLift J.base.base.p J.base.base.d (trMat tr J r s) T ∧
      (FlagOut.U J.base.base.p J.base.base.d J.base.flag r).map
        (T : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p]
          Vec J.base.base.p J.base.base.d) = FlagOut.U J.base.base.p J.base.base.d
            J.base.flag s := by
  obtain ⟨_, -, h2⟩ := trAns_spec J htr hJ hr hs
  unfold sameOrb at hrs
  cases hx : (trAns tr J r s).1 with
  | none => rw [hx] at hrs; exact absurd hrs (by simp)
  | some ws => exact h2 ws.1 ws.2 hx

/-- Two blocks lie in one orbit of `H`. -/
def SameOrbit (J : AltDomInst) (r s : ℕ) : Prop :=
  ∃ h ∈ J.base.base.H, (FlagOut.U J.base.base.p J.base.base.d J.base.flag r).map
    (h : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p] Vec J.base.base.p
      J.base.base.d) = FlagOut.U J.base.base.p J.base.base.d J.base.flag s

theorem SameOrbit.refl (r : ℕ) : SameOrbit J r r :=
  ⟨1, J.base.base.H.one_mem, map_one_eq _⟩

theorem SameOrbit.symm {r s : ℕ} (h : SameOrbit J r s) : SameOrbit J s r := by
  obtain ⟨g, hg, hU⟩ := h
  refine ⟨g⁻¹, J.base.base.H.inv_mem hg, ?_⟩
  rw [← hU, ← map_mul_eq, inv_mul_cancel, map_one_eq]

theorem SameOrbit.trans {r s u : ℕ} (h : SameOrbit J r s) (h' : SameOrbit J s u) :
    SameOrbit J r u := by
  obtain ⟨g, hg, hU⟩ := h
  obtain ⟨g', hg', hU'⟩ := h'
  refine ⟨g' * g, J.base.base.H.mul_mem hg' hg, ?_⟩
  rw [map_mul_eq, hU, hU']

/-- **The representative of an orbit** lies in the orbit, among the blocks. -/
theorem repOf_spec {tr : PermGrp × ℕ × ℕ → TransOut × SLP} (htr : TrSpec tr)
    (hJ : J.base.Valid) {s : ℕ} (hs : s < FlagOut.t J.base.flag) :
    repOf tr J s < FlagOut.t J.base.flag ∧ sameOrb tr J (repOf tr J s) s = true ∧
      SameOrbit J (repOf tr J s) s := by
  unfold repOf
  have hex : ∃ r ∈ List.range (FlagOut.t J.base.flag), sameOrb tr J r s = true :=
    ⟨s, List.mem_range.2 hs, (sameOrb_iff J htr hJ hs hs).2 (SameOrbit.refl J s)⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
  rw [hr, Option.getD_some]
  have hmem := List.mem_of_find?_eq_some hr
  have hr' := List.find?_some hr
  have hrt := List.mem_range.1 hmem
  exact ⟨hrt, hr', (sameOrb_iff J htr hJ hrt hs).1 hr'⟩

/-- **The representative depends only on the orbit.** -/
theorem repOf_eq {tr : PermGrp × ℕ × ℕ → TransOut × SLP} (htr : TrSpec tr)
    (hJ : J.base.Valid) {s s' : ℕ} (hs : s < FlagOut.t J.base.flag)
    (hs' : s' < FlagOut.t J.base.flag) (hss : SameOrbit J s s') :
    repOf tr J s = repOf tr J s' := by
  unfold repOf
  have hP : ∀ r ∈ List.range (FlagOut.t J.base.flag), sameOrb tr J r s = sameOrb tr J r s' := by
    intro r hr
    have hrt := List.mem_range.1 hr
    rw [Bool.eq_iff_iff, sameOrb_iff J htr hJ hrt hs, sameOrb_iff J htr hJ hrt hs']
    exact ⟨fun h => SameOrbit.trans J h hss, fun h => SameOrbit.trans J h hss.symm⟩
  have : (List.range (FlagOut.t J.base.flag)).find? (fun r => sameOrb tr J r s) =
      (List.range (FlagOut.t J.base.flag)).find? (fun r => sameOrb tr J r s') :=
    List.find?_congr hP
  rw [this]
  have hex : ∃ r ∈ List.range (FlagOut.t J.base.flag), sameOrb tr J r s' = true :=
    ⟨s', List.mem_range.2 hs', (sameOrb_iff J htr hJ hs' hs').2 (SameOrbit.refl J s')⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
  rw [hr]
  rfl

end Trans

end GroupIso.W4AltDom
