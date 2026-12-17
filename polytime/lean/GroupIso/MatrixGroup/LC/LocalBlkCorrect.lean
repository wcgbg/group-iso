import GroupIso.MatrixGroup.LC.LocalBlkSpec

/-!
# `thm:large-component`, item 1: the block group and lifts, the specifications

`matrix:step-2-large-local-components-diagonal-links`, `app:matrix-operations`, `thm:group-1`. With algorithms meeting the specifications of the
cited permutation-group operations (`PSSpec`: pointwise stabilisers, `OrdSpec`: orders,
`MembSpecL`: constructive membership; the forms of `Cited.sims71_pointwiseStabilizer`,
`Cited.sims71_order` and `Cited.sims71_membership`):

* `stabLifts_spec`: the lifts `stabLifts` lie in `H` and generate `Stab_H(U_s)`;
* `blockAlg_spec`: `blockAlg` meets `LC.BlockSpec`;
* `liftOne_spec`, `liftAlg_spec`: `liftAlg` meets the specification of `LC.lift_gens`.
-/

namespace GroupIso.MatrixGroup.W3Local

open Matrix GroupIso.GroupIsoSec.ModAlg
open LCLinks (IsLift vecPermL vecHom vecHom_injective vecPermL_rep matOpsF normF
  matOpsF_evalL_spec isLift_normF liftsOK_normF_of_isLift matGroup_eq_closure exists_forall₂_lifts
  forall₂_mem_left forall₂_mem_right)
open LC (BlockOut BlockSpec)

/-- The specification of a pointwise-stabiliser algorithm (`Cited.sims71_pointwiseStabilizer`). -/
def PSSpec (ps : PermGrp × List ℕ → ElemsOut) : Prop :=
  ∀ (I : PermGrp) (A : List ℕ), I.Valid → (∀ a ∈ A, a < I.m) →
    GensOutSpec I.m I.gens (ps (I, A)) (I.pointwiseStab A)

/-- The specification of an order algorithm (`Cited.sims71_order`). -/
def OrdSpec (ord : PermGrp → ℕ) : Prop := ∀ I : PermGrp, I.Valid → ord I = Nat.card I.G

/-- The specification of a constructive-membership algorithm (`Cited.sims71_membership`). -/
def MembSpecL (mem : PermGrp × List ℕ → Option SLP) : Prop :=
  ∀ (I : PermGrp) (σ : List ℕ), I.Valid → (∃ τ, PermRep I.m σ τ) → I.MembSpec σ (mem (I, σ))

/-! ### The block stabiliser -/

/-- **The lifts generate the block stabiliser**: `stabLifts` lists elements of `H` that generate
`Stab_H(U_s)` (`thm:group-1`, `app:matrix-operations`). -/
theorem stabLifts_spec {ps : PermGrp × List ℕ → ElemsOut} (hps : PSSpec ps) {J : LargeCompInst}
    (hJ : J.Valid) {s : ℕ} (hs : s < FlagOut.t J.flag) :
    ∃ es : List (GLin (ZMod J.base.p) (Vec J.base.p J.base.d)),
      List.Forall₂ (IsLift J.base.p J.base.d) (stabLifts ps J s) es ∧
      (∀ e ∈ es, e ∈ J.base.H) ∧
      Subgroup.closure {e | e ∈ es} =
        stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s) := by
  obtain ⟨hV, hS⟩ := hJ
  have : Fact J.base.p.Prime := ⟨hV.prime⟩
  have hb : J.base.p ^ J.base.d ≤ J.base.budget := hV.budget
  -- the generators of `H` as group elements
  have hgu : ∀ M ∈ J.base.gens, ∃ g : GLin (ZMod J.base.p) (Vec J.base.p J.base.d),
      IsLift J.base.p J.base.d M g := fun M hM =>
    exists_isLift_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hV.gens M hM).2)
  obtain ⟨es0, hes0⟩ := exists_forall₂_isLift hgu
  have hG0 : J.base.H = Subgroup.closure {e | e ∈ es0} := matGroup_eq_closure hes0
  have hH : ∀ e ∈ es0, e ∈ J.base.H := fun e he => by
    rw [hG0]; exact Subgroup.subset_closure he
  set esK : List J.base.H := es0.pmap Subtype.mk hH
  have hesK : List.Forall₂ (fun M (k : J.base.H) => IsLift J.base.p J.base.d M k)
      J.base.gens esK := forall₂_pmap hes0 hH
  have hval : esK.map Subtype.val = es0 := map_val_pmap es0 hH
  have htop : Subgroup.closure {k | k ∈ esK} = ⊤ := by
    apply Subgroup.map_injective J.base.H.subtype_injective
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    conv_rhs => rw [hG0]
    rw [← hval]
    congr 1
    ext g
    simp
  -- the faithful action on `F_p^d ⊔ blocks`
  let φ : J.base.H →* Equiv.Perm (Fin ((allVecs J.base.p J.base.d J.base.budget).length +
      FlagOut.t J.flag)) :=
    (pairHomN hb).comp (J.base.H.subtype.prod (blkPermHom hS))
  have hφ : Function.Injective φ := fun a b hab =>
    Subtype.ext (congrArg Prod.fst (pairHomN_injective hb hab))
  have hgens : List.Forall₂ (PermRep ((allVecs J.base.p J.base.d J.base.budget).length +
      FlagOut.t J.flag)) (stabGrp J).gens (esK.map φ) := by
    show List.Forall₂ _ (stabGensL J.base.p J.base.d J.base.budget J.flag J.base.gens) _
    rw [stabGensL, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hesK.imp fun M k hMk => pairL_rep (vecPermL_rep hb hMk) (blkPerm_rep hS k hMk)
  have hvalid : (stabGrp J).Valid := fun l hl => by
    obtain ⟨σ, -, hσ⟩ := forall₂_mem_left hgens hl
    exact ⟨σ, hσ⟩
  have hpts : ∀ a ∈ [(allVecs J.base.p J.base.d J.base.budget).length + s], a < (stabGrp J).m := by
    intro a ha
    rw [List.mem_singleton.1 ha]
    show _ + s < _ + FlagOut.t J.flag
    omega
  have hout := hps _ _ hvalid hpts
  set P := (ps (stabGrp J, [(allVecs J.base.p J.base.d J.base.budget).length + s])).2 with hP
  have hkey := eval_stab_iff φ hφ hgens hout
  have hfix : ∀ k : J.base.H, (∀ a : Fin ((allVecs J.base.p J.base.d J.base.budget).length +
      FlagOut.t J.flag), (a : ℕ) ∈ [(allVecs J.base.p J.base.d J.base.budget).length + s] →
        φ k a = a) ↔ (k : GLin (ZMod J.base.p) (Vec J.base.p J.base.d)) ∈
          stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s) := by
    intro k
    have e1 := pairHomN_fix_iff hb ((k : GLin (ZMod J.base.p) (Vec J.base.p J.base.d)),
      blkPermHom hS k) ⟨s, hs⟩
    have e2 := blkPermHom_fix_iff hS k ⟨s, hs⟩
    rw [← e2, ← e1]
    constructor
    · intro h
      exact h _ (by simp)
    · intro h a ha
      have : a = Fin.natAdd _ ⟨s, hs⟩ := Fin.ext (by simpa using ha)
      rw [this]
      exact h
  -- the evaluated lifts
  have hraw := matOpsF_evalL_spec hes0 P
  have heval : P.eval es0 = (P.eval esK).map Subtype.val := by
    rw [← hval]
    exact SLP.eval_map J.base.H.subtype esK P
  rw [heval] at hraw
  refine ⟨(P.eval esK).map Subtype.val, ?_, ?_, ?_⟩
  · show List.Forall₂ _ ((matOpsF.evalL _ _ P).map _) _
    rw [List.forall₂_map_left_iff]
    exact hraw.imp fun M g h => isLift_normF h
  · intro e he
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
    exact k.2
  · have hcl : Subgroup.closure {e | e ∈ (P.eval esK).map Subtype.val} =
        (Subgroup.closure {k | k ∈ P.eval esK}).map J.base.H.subtype := by
      rw [MonoidHom.map_closure]
      congr 1
      ext g
      simp
    rw [hcl]
    ext g
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact (hfix k).1 ((hkey k).1 hk).2
    · intro hg
      refine ⟨⟨g, hg.1⟩, (hkey _).2 ⟨by rw [htop]; exact Subgroup.mem_top _, (hfix _).2 hg⟩, rfl⟩

/-! ### The block action -/

/-- **`blockAlg` meets the specification of the block action.** -/
theorem blockAlg_spec {ps : PermGrp × List ℕ → ElemsOut} (hps : PSSpec ps)
    {ord : PermGrp → ℕ} (hord : OrdSpec ord) {J : LargeCompInst} (hJ : J.Valid) {s : ℕ}
    (hs : s < FlagOut.t J.flag) :
    BlockSpec J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
      (FlagOut.U J.base.p J.base.d J.flag s) (blockAlg ps ord (J, s)) := by
  have hV := hJ.1
  have hS := hJ.2
  have : Fact J.base.p.Prime := ⟨hV.prime⟩
  have hbas := basL_basOK hS hs
  obtain ⟨es, hes, hesH, hcl⟩ := stabLifts_spec hps hJ hs
  have hmg : matGroup J.base.p J.base.d (stabLifts ps J s) =
      stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s) := by
    rw [matGroup_eq_closure hes, hcl]
  have hesS : ∀ e ∈ es, e ∈ stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s) :=
    fun e he => hcl ▸ Subgroup.subset_closure he
  have hlifts : LiftsOK J.base.p J.base.d J.base.H (stabLifts ps J s) := by
    intro M hM
    obtain ⟨e, he, hMe⟩ := forall₂_mem_left hes hM
    unfold stabLifts at hM
    obtain ⟨M', -, rfl⟩ := List.mem_map.1 hM
    exact ⟨⟨LCLinks.normF_wf hV.prime.one_lt.le _ _, isUnit_det_of_isLift hMe⟩,
      e, hesH e he, hMe.symm⟩
  have hmats : ∀ M ∈ blkMats ps J s, MatOK J.base.p (basL J.base.p J.base.d J.flag s).length M := by
    intro M hM
    obtain ⟨M', hM', rfl⟩ := List.mem_map.1 hM
    obtain ⟨e, he, hM'e⟩ := forall₂_mem_left hes hM'
    exact ⟨blkMatL_wf _ _ _, isUnit_det_of_isLift (blkMatL_isLift hS hs (hesS e he) hM'e)⟩
  refine ⟨basL_wf hS s, basOK_card hbas, ?_, hlifts, ?_, ?_, hmats, ?_, ?_⟩
  · show FlagOut.L J.base.p J.base.d J.flag s ⊔ vecSpan J.base.p J.base.d
      (basL J.base.p J.base.d J.flag s) = _
    rw [← span_basV]
    exact hbas.span
  · show matGroup J.base.p J.base.d (stabLifts ps J s) ⊔ _ = _
    rw [hmg]
    exact sup_eq_left.2 fun g hg => ⟨hg.1, hg.2.1⟩
  · show (blkMats ps J s).length = (stabLifts ps J s).length
    simp [blkMats]
  · intro j hj y
    have hj' : j < (stabLifts ps J s).length := hj
    obtain ⟨e, he, hMe⟩ := forall₂_mem_left hes (List.getElem_mem hj')
    have hgetD : (blkMats ps J s).getD j [] = blkMatL J.base.p J.base.d
        (basL J.base.p J.base.d J.flag s) (lSpanL J.flag s) (stabLifts ps J s)[j] := by
      rw [blkMats, List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
    have := blkMatL_rel hbas (vecSpan_lSpanL _ _ _ _) (M := (stabLifts ps J s)[j])
      (fun u hu => by rw [hMe]; exact LC.stab_mapsU (hesS e he) u hu) y
    rw [← hgetD] at this
    exact this
  · show ord (blkGrp J.base.p (basL J.base.p J.base.d J.flag s).length J.base.budget
      (blkMats ps J s)) = Nat.card (matGroup J.base.p (basL J.base.p J.base.d J.flag s).length
        (blkMats ps J s))
    have hbn : J.base.p ^ (basL J.base.p J.base.d J.flag s).length ≤ J.base.budget :=
      (Nat.pow_le_pow_right hV.prime.pos (basOK_le hbas)).trans hV.budget
    obtain ⟨xs, hxs⟩ := exists_forall₂_isLift (n := (basL J.base.p J.base.d J.flag s).length)
      (l := blkMats ps J s) fun M hM =>
        exists_isLift_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hmats M hM).2)
    have hgens : List.Forall₂ (PermRep _)
        (blkGrp J.base.p (basL J.base.p J.base.d J.flag s).length J.base.budget
          (blkMats ps J s)).gens (xs.map (vecHom hbn)) := by
      show List.Forall₂ _ ((blkMats ps J s).map _) _
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hxs.imp fun M x h => vecPermL_rep hbn h
    have hvalid : (blkGrp J.base.p (basL J.base.p J.base.d J.flag s).length J.base.budget
        (blkMats ps J s)).Valid := fun l hl => by
      obtain ⟨σ, -, hσ⟩ := forall₂_mem_left hgens hl
      exact ⟨σ, hσ⟩
    rw [hord _ hvalid]
    show Nat.card (genGroup (allVecs J.base.p (basL J.base.p J.base.d J.flag s).length
      J.base.budget).length _) = _
    rw [genGroup_eq_map (vecHom hbn) hgens, ← matGroup_eq_closure hxs,
      Subgroup.card_map_of_injective (vecHom_injective hbn)]

/-! ### Lifts -/

/-- **One lift** (`sec:matrix-group`, `app:matrix-operations`): for `y` listing an element of
`P_s = ⟨mats⟩`, `liftOne` lists an element of `Stab_H(U_s)` acting on `U_s/L_s` by `y`. -/
theorem liftOne_spec {mem : PermGrp × List ℕ → Option SLP} (hmem : MembSpecL mem)
    {J : LargeCompInst} (hJ : J.Valid) {s : ℕ} (hs : s < FlagOut.t J.flag) {b : BlockOut}
    (hb : BlockSpec J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
      (FlagOut.U J.base.p J.base.d J.flag s) b)
    {y : FMat} (hy : MatOK J.base.p b.1.length y ∧ ∃ g ∈ matGroup J.base.p b.1.length b.2.2.1,
      (g : Vec J.base.p b.1.length →ₗ[ZMod J.base.p] Vec J.base.p b.1.length) =
        matLin J.base.p b.1.length y) :
    ∃ g ∈ stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s),
      IsLift J.base.p J.base.d (liftOne mem ((J, s), b) y) g ∧
      ∀ v, (g : Vec J.base.p J.base.d →ₗ[ZMod J.base.p] Vec J.base.p J.base.d)
          (LC.liftL (LC.basOf J.base.p J.base.d b) v) -
        LC.liftL (LC.basOf J.base.p J.base.d b) (matLin J.base.p b.1.length y v) ∈
          FlagOut.L J.base.p J.base.d J.flag s := by
  have hV := hJ.1
  have hS := hJ.2
  have : Fact J.base.p.Prime := ⟨hV.prime⟩
  have hLU : FlagOut.L J.base.p J.base.d J.flag s ≤ FlagOut.U J.base.p J.base.d J.flag s :=
    (flag_U_le J.base.H J.flag hS s hs).1.le
  have hBas : LC.BasOK (FlagOut.L J.base.p J.base.d J.flag s)
      (FlagOut.U J.base.p J.base.d J.flag s) (LC.basOf J.base.p J.base.d b) :=
    LC.basOK_of_card hLU (by
      rw [show LC.basOf J.base.p J.base.d b = basV J.base.p J.base.d b.1 from rfl, span_basV]
      exact hb.span) hb.dim
  have hbn : J.base.p ^ b.1.length ≤ J.base.budget :=
    (Nat.pow_le_pow_right hV.prime.pos (basOK_le hBas)).trans hV.budget
  have hLH : ∀ h ∈ J.base.H, (FlagOut.L J.base.p J.base.d J.flag s).map
      (h : Vec J.base.p J.base.d →ₗ[ZMod J.base.p] Vec J.base.p J.base.d) =
        FlagOut.L J.base.p J.base.d J.flag s :=
    fun h hh => flag_L_map J.base.H J.flag hS s hs h hh
  -- the listed lifts as elements of the stabiliser
  obtain ⟨es, hes, -⟩ := exists_forall₂_lifts hb.lifts
  have hesS : ∀ e ∈ es, e ∈ stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s) := by
    intro e he
    obtain ⟨M, hM, hMe⟩ := forall₂_mem_right hes he
    rw [← hb.gen]
    exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨M, hM, hMe.symm⟩)
  set esS : List (stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s)) :=
    es.pmap Subtype.mk hesS
  have hvalS : esS.map Subtype.val = es := map_val_pmap es hesS
  set ψ := LC.stabHom hBas hLH
  -- the listed matrices are the images of the listed lifts
  have hstab : List.Forall₂ (fun M (k : stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s)) =>
      IsLift J.base.p b.1.length M (ψ k)) b.2.2.1 esS := by
    have hlen : b.2.2.1.length = esS.length := by
      rw [hb.len, hes.length_eq]
      simp [esS]
    refine List.forall₂_of_length_eq_of_get hlen fun i h1 h2 => ?_
    simp only [List.get_eq_getElem]
    have hi : i < b.2.1.length := hb.len ▸ h1
    have hie : i < es.length := hes.length_eq ▸ hi
    have hMe : IsLift J.base.p J.base.d b.2.1[i] es[i] := by
      have := hes.get hi hie
      simpa using this
    have hesSi : ((esS[i] : stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s)) :
        GLin (ZMod J.base.p) (Vec J.base.p J.base.d)) = es[i] := by
      simp [esS]
    refine (LC.stabHom_eq_of hBas hLH fun v => ?_).symm
    have := hb.rel i hi v
    rw [List.getD_eq_getElem _ _ h1, hMe] at this
    rw [hesSi]
    exact this
  have hstab' : List.Forall₂ (IsLift J.base.p b.1.length) b.2.2.1 (esS.map ψ) := by
    rw [List.forall₂_map_right_iff]
    exact hstab
  -- the block group as a permutation group
  have hgens : List.Forall₂ (PermRep (allVecs J.base.p b.1.length J.base.budget).length)
      (blkGrp J.base.p b.1.length J.base.budget b.2.2.1).gens
      (esS.map ((vecHom hbn).comp ψ)) := by
    show List.Forall₂ _ (b.2.2.1.map _) _
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hstab.imp fun M k h => vecPermL_rep hbn h
  have hvalid : (blkGrp J.base.p b.1.length J.base.budget b.2.2.1).Valid := fun l hl => by
    obtain ⟨σ, -, hσ⟩ := forall₂_mem_left hgens hl
    exact ⟨σ, hσ⟩
  obtain ⟨-, g, hg, hgy⟩ := hy
  have hyg : IsLift J.base.p b.1.length y g := hgy.symm
  have hσ := vecPermL_rep (budget := J.base.budget) hbn hyg
  have hmat : matGroup J.base.p b.1.length b.2.2.1 =
      (Subgroup.closure {k | k ∈ esS}).map ψ := by
    rw [matGroup_eq_closure hstab', MonoidHom.map_closure]
    congr 1
    ext x
    simp
  have hτ : vecHom hbn g ∈ (Subgroup.closure {k | k ∈ esS}).map ((vecHom hbn).comp ψ) := by
    rw [hmat] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    exact ⟨k, hk, rfl⟩
  have hm := hmem _ _ hvalid ⟨_, hσ⟩
  obtain ⟨P, z, hP, hPz, hfz⟩ := eval_memb ((vecHom hbn).comp ψ) hgens hσ hτ hm
  have hψz : ψ z = g := vecHom_injective hbn hfz
  -- the program evaluated on the listed lifts
  have hraw := matOpsF_evalL_spec hes P
  have heval : P.eval es = [(z : GLin (ZMod J.base.p) (Vec J.base.p J.base.d))] := by
    have := SLP.eval_map (stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s)).subtype esS P
    rw [hPz] at this
    rw [← hvalS]
    exact this
  rw [heval] at hraw
  obtain ⟨M, hM1, hM2⟩ : ∃ M, matOpsF.evalL (J.base.p, J.base.d) b.2.1 P = [M] ∧
      IsLift J.base.p J.base.d M z := by
    generalize matOpsF.evalL (J.base.p, J.base.d) b.2.1 P = l at hraw
    cases hraw with
    | cons h1 h2 =>
      cases h2
      exact ⟨_, rfl, h1⟩
  have hout : liftOne mem ((J, s), b) y = normF J.base.p J.base.d M := by
    show normF J.base.p J.base.d ((matOpsF.evalL (J.base.p, J.base.d) b.2.1
      ((mem (blkGrp J.base.p b.1.length J.base.budget b.2.2.1,
        vecPermL J.base.p b.1.length J.base.budget y)).getD ⟨[], []⟩)).getD 0 []) = _
    rw [hP, Option.getD_some, hM1]
    rfl
  refine ⟨z, z.2, ?_, fun v => ?_⟩
  · rw [hout]
    exact isLift_normF hM2
  · have := LC.stabHom_spec hBas hLH z v
    rw [show LC.stabHom hBas hLH z = g from hψz, hgy] at this
    exact this

/-- **`liftAlg` meets the specification of `lift_gens`.** -/
theorem liftAlg_spec {mem : PermGrp × List ℕ → Option SLP} (hmem : MembSpecL mem)
    (J : LargeCompInst) (s : ℕ) (b : BlockOut) (ys : List FMat) (hJ : J.Valid)
    (hs : s < FlagOut.t J.flag)
    (hb : BlockSpec J.base.H (FlagOut.L J.base.p J.base.d J.flag s)
      (FlagOut.U J.base.p J.base.d J.flag s) b)
    (hys : LiftsOK J.base.p b.1.length (matGroup J.base.p b.1.length b.2.2.1) ys) :
    (liftAlg mem (((J, s), b), ys)).length = ys.length ∧
      LiftsOK J.base.p J.base.d J.base.H (liftAlg mem (((J, s), b), ys)) ∧
      ∀ j (hj : j < ys.length), ∃ g ∈ stabSub J.base.H (FlagOut.U J.base.p J.base.d J.flag s),
        (g : Vec J.base.p J.base.d →ₗ[ZMod J.base.p] Vec J.base.p J.base.d) =
          matLin J.base.p J.base.d ((liftAlg mem (((J, s), b), ys)).getD j []) ∧
        ∀ y, (g : Vec J.base.p J.base.d →ₗ[ZMod J.base.p] Vec J.base.p J.base.d)
            (LC.liftL (LC.basOf J.base.p J.base.d b) y) -
          LC.liftL (LC.basOf J.base.p J.base.d b) (matLin J.base.p b.1.length ys[j] y) ∈
            FlagOut.L J.base.p J.base.d J.flag s := by
  have hV := hJ.1
  have : Fact J.base.p.Prime := ⟨hV.prime⟩
  refine ⟨by simp [liftAlg], fun M hM => ?_, fun j hj => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hM
    obtain ⟨g, hg, hlift, -⟩ := liftOne_spec hmem hJ hs hb (hys y hy)
    exact ⟨⟨LCLinks.normF_wf hV.prime.one_lt.le _ _, isUnit_det_of_isLift hlift⟩, g, hg.1,
      hlift.symm⟩
  · obtain ⟨g, hg, hlift, hrel⟩ := liftOne_spec hmem hJ hs hb (hys ys[j] (List.getElem_mem hj))
    refine ⟨g, hg, ?_, hrel⟩
    rw [liftAlg, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    exact hlift.symm

end GroupIso.MatrixGroup.W3Local
