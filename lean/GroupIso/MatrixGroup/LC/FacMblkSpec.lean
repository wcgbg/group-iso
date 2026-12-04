import GroupIso.MatrixGroup.LC.FacMblkAlg

/-!
# `app:matrix-links`: generators of `M_blk`, correctness

* `nRaw_spec`, `nGens_spec`: `nGens` generates `H ∩ N_blk` (`blkPermHom_eq_one_iff`,
  `pairs_stab_iff_norm`);
* `mRawOf_spec`, `mStep_spec`: one block, the elements of `⟨gs⟩·O_p(H)` lying in `Ŝ_j`;
* `mblkAlg_spec`: the fold over the blocks gives `M_blk`.
-/

namespace GroupIso.MatrixGroup.LCLinks

open Matrix GroupIso.GroupIsoSec.ModAlg Equiv

/-! ### The action on `F_p^d ⊔ blocks` -/

section NHom

variable {p : ℕ} [Fact p.Prime] {d budget t : ℕ} (hb : p ^ d ≤ budget)

/-- `GL(F_p^d) × Sym(t)` acting on `F_p^d ⊔ Fin t`. -/
noncomputable def pairHomN : GLin (ZMod p) (Vec p d) × Perm (Fin t) →*
    Perm (Fin ((allVecs p d budget).length + t)) :=
  (sumPermHom _ _).comp (MonoidHom.prodMap (vecHom hb) (MonoidHom.id _))

theorem pairHomN_injective : Function.Injective (pairHomN (t := t) hb) :=
  sumPermHom_injective.comp (Function.Injective.prodMap (vecHom_injective hb) Function.injective_id)

theorem pairHomN_fixes_iff (x : GLin (ZMod p) (Vec p d) × Perm (Fin t)) :
    (∀ a : Fin ((allVecs p d budget).length + t),
      (a : ℕ) ∈ (List.range t).map (fun i => (allVecs p d budget).length + i) →
        pairHomN hb x a = a) ↔ x.2 = 1 := by
  constructor
  · intro h
    ext i
    have hi := h (Fin.natAdd _ i) (List.mem_map.2 ⟨i, List.mem_range.2 i.2, by simp⟩)
    simp only [pairHomN, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_prodMap,
      Prod.map] at hi
    rw [sumPermHom_right] at hi
    have := congrArg (fun t : Fin _ => (t : ℕ)) hi
    simp only [Fin.val_natAdd, add_right_inj] at this
    simpa using this
  · intro h a ha
    obtain ⟨i, hi, hia⟩ := List.mem_map.1 ha
    have ha' : a = Fin.natAdd _ ⟨i, List.mem_range.1 hi⟩ := Fin.ext (by simp [hia])
    rw [ha']
    simp only [pairHomN, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_prodMap,
      Prod.map, h]
    rw [sumPermHom_right]
    rfl

end NHom

/-! ### `N_blk` -/

theorem map_val_pmap' {β : Type*} {P : β → Prop} (l : List β) (hP : ∀ b ∈ l, P b) :
    (l.pmap Subtype.mk hP).map Subtype.val = l := map_val_pmap l hP

/-- **The evaluated pointwise stabiliser of the blocks** generates `H ∩ N_blk`. -/
theorem nRaw_spec {ps : PermGrp × List ℕ → ElemsOut} (hps : PSSpec ps) {c₀ : ℕ}
    {J : LinksInst} (hJ : J.Valid c₀) :
    ∃ es : List (GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))),
      List.Forall₂ (IsLift (pOf J) (dOf J)) (nRaw J ps) es ∧
      (∀ e ∈ es, e ∈ J.base.base.H) ∧
      ∀ g, g ∈ Subgroup.closure {e | e ∈ es} ↔
        g ∈ J.base.base.H ∧ g ∈ nblk (pOf J) (dOf J) J.base.base.H J.base.flag := by
  obtain ⟨⟨hV, hS⟩, -, -⟩ := hJ
  have : Fact (pOf J).Prime := ⟨hV.prime⟩
  have hb : pOf J ^ dOf J ≤ bdOf J := hV.budget
  -- the generators of `H` as group elements
  have hgu : ∀ M ∈ J.base.base.gens, ∃ g : GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J)),
      IsLift (pOf J) (dOf J) M g := fun M hM =>
    exists_isLift_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (hV.gens M hM).2)
  obtain ⟨es0, hes0⟩ := exists_forall₂_isLift hgu
  have hG0 : J.base.base.H = Subgroup.closure {e | e ∈ es0} := matGroup_eq_closure hes0
  have hH : ∀ e ∈ es0, e ∈ J.base.base.H := fun e he => by
    rw [hG0]; exact Subgroup.subset_closure he
  set esK : List J.base.base.H := es0.pmap Subtype.mk hH
  have hesK : List.Forall₂ (fun M (k : J.base.base.H) => IsLift (pOf J) (dOf J) M k)
      J.base.base.gens esK := forall₂_pmap hes0 hH
  have hval : esK.map Subtype.val = es0 := map_val_pmap es0 hH
  have hclK : (Subgroup.closure {k | k ∈ esK}).map J.base.base.H.subtype = J.base.base.H := by
    rw [MonoidHom.map_closure]
    conv_rhs => rw [hG0]
    rw [← hval]
    congr 1
    ext g
    simp
  set ψ := blkPermHom hS
  have hnorm : ∀ g ∈ Subgroup.closure {k | k ∈ esK},
      ∀ z ∈ Subgroup.closure {z | z ∈ ([] : List (Perm (Fin (FlagOut.t J.base.flag))))},
        (ψ g)⁻¹ * z * ψ g ∈ Subgroup.closure {z | z ∈ ([] : List (Perm (Fin (FlagOut.t J.base.flag))))} := by
    intro g _ z hz
    have hz1 : z = 1 := by
      have : Subgroup.closure {z | z ∈ ([] : List (Perm (Fin (FlagOut.t J.base.flag))))} = ⊥ := by
        rw [eq_bot_iff, Subgroup.closure_le]
        intro x hx
        simp at hx
      rw [this] at hz
      exact hz
    rw [hz1, mul_one, inv_mul_cancel]
    exact Subgroup.one_mem _
  set xs := pairsOf ψ esK [] with hxs
  have hgens : List.Forall₂ (PermRep (n1Of J + tOf J)) (nGensL J) (xs.map (pairHomN hb)) := by
    rw [nGensL, hxs, pairsOf, List.map_nil, List.append_nil, List.map_map,
      List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hesK.imp fun M k hMk => pairL_rep (vecPermL_rep hb hMk) (blkPerm_rep hS k hMk)
  have hvalid : (nGrp J).Valid := fun l hl => by
    obtain ⟨σ, -, hσ⟩ := forall₂_mem_left hgens hl
    exact ⟨σ, hσ⟩
  have hpts : ∀ a ∈ nPts J, a < (nGrp J).m := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range.1 hi
    show n1Of J + i < n1Of J + tOf J
    omega
  obtain ⟨-, hcl⟩ := hps _ _ hvalid hpts
  set P := (ps (nGrp J, nPts J)).2 with hP
  set Ev := P.eval xs with hEvdef
  have hdec : (nGrp J).gens.map (decPerm (nGrp J).m) = xs.map (pairHomN hb) :=
    map_decPerm_of_forall₂ hgens
  have hEvρ : P.eval ((nGrp J).gens.map (decPerm (nGrp J).m)) = Ev.map (pairHomN hb) := by
    rw [hdec]
    exact SLP.eval_map (pairHomN hb) xs P
  have hGρ : (nGrp J).G = (Subgroup.closure {x | x ∈ xs}).map (pairHomN hb) := by
    show genGroup (n1Of J + tOf J) (nGensL J) = _
    rw [genGroup, MonoidHom.map_closure]
    congr 1
    ext σ
    constructor
    · rintro ⟨l, hl, hσ⟩
      obtain ⟨τ, hτ, hlτ⟩ := forall₂_mem_left hgens hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hτ
      exact ⟨x, hx, (hσ.unique hlτ).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨l, hl, hlx⟩ := forall₂_mem_right hgens (List.mem_map_of_mem hx)
      exact ⟨l, hl, hlx⟩
  have hEv : ∀ x, x ∈ Subgroup.closure {x | x ∈ Ev} ↔
      x ∈ Subgroup.closure {x | x ∈ xs} ∧ x.2 = 1 := by
    intro x
    have hmap : Subgroup.closure {h | h ∈ Ev.map (pairHomN hb)} =
        (Subgroup.closure {x | x ∈ Ev}).map (pairHomN hb) := by
      rw [MonoidHom.map_closure]
      congr 1
      ext σ
      simp
    have h1 : pairHomN hb x ∈ Subgroup.closure {h | h ∈ Ev.map (pairHomN hb)} ↔
        x ∈ Subgroup.closure {x | x ∈ Ev} := by
      rw [hmap]
      exact ⟨fun ⟨y, hy, hyx⟩ => pairHomN_injective hb hyx ▸ hy, fun h => ⟨x, h, rfl⟩⟩
    rw [← h1, ← SetLike.mem_coe, ← hEvρ, hcl]
    show (pairHomN hb x ∈ (nGrp J).G ∧ _) ↔ _
    rw [hGρ]
    exact and_congr ⟨fun ⟨y, hy, hyx⟩ => pairHomN_injective hb hyx ▸ hy,
      fun h => ⟨x, h, rfl⟩⟩ (pairHomN_fixes_iff hb x)
  have hlifts : List.Forall₂ (IsLift (pOf J) (dOf J)) J.base.base.gens (xs.map Prod.fst) := by
    rw [hxs, pairsOf, List.map_nil, List.append_nil, List.map_map, List.forall₂_map_right_iff]
    exact hesK
  have hraw := matOpsF_evalL_spec hlifts P
  have hfst : P.eval (xs.map Prod.fst) = Ev.map Prod.fst := by
    have := SLP.eval_map (MonoidHom.fst (GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J)))
      (Perm (Fin (FlagOut.t J.base.flag)))) xs P
    exact this
  rw [hfst] at hraw
  have hEvxs : ∀ x ∈ Ev, x ∈ Subgroup.closure {x | x ∈ xs} := SLP.eval_mem_closure xs P
  refine ⟨Ev.map Prod.fst, hraw, ?_, fun g => ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨k, -, z, -, rfl⟩ := closure_pairs_le_norm hnorm (hEvxs x hx)
    exact k.2
  · have hcl1 : Subgroup.closure {e | e ∈ Ev.map Prod.fst} =
        (Subgroup.closure {x | x ∈ Ev}).map (MonoidHom.fst _ _) := by
      rw [MonoidHom.map_closure]
      congr 1
      ext e
      simp
    rw [hcl1]
    have step1 : g ∈ (Subgroup.closure {x | x ∈ Ev}).map (MonoidHom.fst _ _) ↔
        ∃ x ∈ Subgroup.closure {x | x ∈ xs}, x.2 = 1 ∧ x.1 = g := by
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ((hEv x).1 hx).1, ((hEv x).1 hx).2, rfl⟩
      · rintro ⟨x, hx, h2, rfl⟩
        exact ⟨x, (hEv x).2 ⟨hx, h2⟩, rfl⟩
    rw [step1, pairs_stab_iff_norm hnorm g]
    have hbot : Subgroup.closure {z | z ∈ ([] : List (Perm (Fin (FlagOut.t J.base.flag))))} = ⊥ := by
      rw [eq_bot_iff, Subgroup.closure_le]
      intro x hx
      simp at hx
    rw [hbot]
    constructor
    · rintro ⟨k, -, rfl, hψ⟩
      exact ⟨k.2, (blkPermHom_eq_one_iff hS k).1 (Subgroup.mem_bot.1 hψ)⟩
    · rintro ⟨hg, hn⟩
      have hg' : g ∈ (Subgroup.closure {k | k ∈ esK}).map J.base.base.H.subtype := by
        rw [hclK]; exact hg
      obtain ⟨k, hk, rfl⟩ := hg'
      exact ⟨k, hk, rfl, Subgroup.mem_bot.2 ((blkPermHom_eq_one_iff hS k).2 hn)⟩

/-! ### One block -/

theorem forall₂_const_map {α β γ δ : Type*} {R : α → β → Prop} {S : γ → δ → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (a : γ) (b : δ) (hab : S a b) :
    List.Forall₂ S (l₁.map fun _ => a) (l₂.map fun _ => b) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons _ _ ih => exact List.Forall₂.cons hab ih

/-- **The evaluated pointwise stabiliser of one block**: its outputs are lifts of elements
generating the elements of `⟨gs⟩` lying in `Ŝ_j`. -/
theorem mRawOf_spec {ps : PermGrp × List ℕ → ElemsOut} (hps : PSSpec ps) {c₀ : ℕ}
    {J : LinksInst} (hJ : J.Valid c₀) {gs : List FMat}
    (hgs : LiftsOK (pOf J) (dOf J) J.base.base.H gs)
    (hle : liftGroup J.base.base.H gs ≤ nblk (pOf J) (dOf J) J.base.base.H J.base.flag) {j : ℕ}
    (hj : j < FlagOut.t J.base.flag) :
    ∃ es : List (GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))),
      List.Forall₂ (IsLift (pOf J) (dOf J)) (mRawOf J ps gs j) es ∧
      (∀ e ∈ es, e ∈ J.base.base.H) ∧
      ∀ g, g ∈ Subgroup.closure {e | e ∈ es} ↔
        g ∈ matGroup (pOf J) (dOf J) gs ∧ g ∈ localS J.base.base.H J.base.flag J.loc j := by
  obtain ⟨⟨hV, hS⟩, -, hlocs⟩ := hJ
  have : Fact (pOf J).Prime := ⟨hV.prime⟩
  have hloc := hlocs j hj
  have hb : pOf J ^ dOf J ≤ bdOf J := hV.budget
  have hn : nOf J j ≤ dOf J := cBas_length_le hS hj
  have hbn : pOf J ^ nOf J j ≤ bdOf J :=
    (Nat.pow_le_pow_right (Fact.out : (pOf J).Prime).pos hn).trans hb
  -- the listed lifts as elements of the stabiliser
  obtain ⟨es0, hes0, hes0H⟩ := exists_forall₂_lifts hgs
  have hG0 : matGroup (pOf J) (dOf J) gs = Subgroup.closure {e | e ∈ es0} :=
    matGroup_eq_closure hes0
  have hmblk : ∀ g ∈ matGroup (pOf J) (dOf J) gs, g ∈ stOf J j := fun g hg =>
    Subgroup.mem_iInf.1 (hle (Subgroup.mem_sup_left hg)) ⟨j, hj⟩
  have hSt : ∀ e ∈ es0, e ∈ stOf J j := fun e he =>
    hmblk e (hG0 ▸ Subgroup.subset_closure he)
  set esK : List (stOf J j) := es0.pmap Subtype.mk hSt
  have hesK : List.Forall₂ (fun M (k : stOf J j) => IsLift (pOf J) (dOf J) M k) gs esK :=
    forall₂_pmap hes0 hSt
  have hval : esK.map Subtype.val = es0 := map_val_pmap es0 hSt
  have hclK : (Subgroup.closure {k | k ∈ esK}).map (stOf J j).subtype =
      matGroup (pOf J) (dOf J) gs := by
    rw [MonoidHom.map_closure, hG0, ← hval]
    congr 1
    ext g
    simp
  -- the block matrices of the listed lifts of `Ŝ_j`
  have hZu : ∀ Z ∈ ysOf J j, ∃ z : GLin (ZMod (pOf J)) (Vec (pOf J) (nOf J j)),
      IsLift (pOf J) (nOf J j) Z z := fun Z hZ => by
    obtain ⟨s, -, hs⟩ := ysL_lifts hS hj hloc Z hZ
    exact ⟨_, hs⟩
  obtain ⟨zsG, hzsG⟩ := exists_forall₂_isLift hZu
  have hZS : Subgroup.closure {z | z ∈ zsG} = sbar (pOf J) (dOf J) J.base.flag J.loc j :=
    (matGroup_eq_closure hzsG).symm
  have hnorm : ∀ g ∈ Subgroup.closure {k | k ∈ esK}, ∀ z ∈ Subgroup.closure {z | z ∈ zsG},
      (psiOf hS hj g)⁻¹ * z * psiOf hS hj g ∈ Subgroup.closure {z | z ∈ zsG} := by
    intro g _ z hz
    rw [hZS] at hz ⊢
    have hn := (sbar_normal hS hj hloc).conj_mem ⟨z, sbar_le_range hS hj hloc hz⟩
      (Subgroup.mem_subgroupOf.2 hz) ⟨(psiOf hS hj g)⁻¹, Subgroup.inv_mem _ ⟨g, rfl⟩⟩
    rw [Subgroup.mem_subgroupOf] at hn
    simpa using hn
  -- the pairs as permutations
  set xs := pairsOf (psiOf hS hj) esK zsG with hxs
  have hgens : List.Forall₂ (PermRep (n1Of J + n2Of J j)) (mGensOf J gs j)
      (xs.map (pairHomL hb hbn)) := by
    rw [mGensOf, hxs, pairsOf, List.map_append]
    refine List.rel_append ?_ ?_
    · rw [List.forall₂_map_left_iff, List.map_map, List.forall₂_map_right_iff]
      exact hesK.imp fun M k hMk => pairL_rep_pair hb hbn hMk (cBlk_isLift hS hj k.2 hMk)
    · rw [List.forall₂_map_left_iff, List.map_map, List.forall₂_map_right_iff]
      exact hzsG.imp fun Z z hZz => pairL_rep_one hb hbn hZz
  have hvalid : (mGrpOf J gs j).Valid := fun l hl => by
    obtain ⟨σ, -, hσ⟩ := forall₂_mem_left hgens hl
    exact ⟨σ, hσ⟩
  have hpts : ∀ a ∈ ptsOf J j, a < (mGrpOf J gs j).m := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range.1 hi
    show n1Of J + i < n1Of J + n2Of J j
    omega
  obtain ⟨-, hcl⟩ := hps _ _ hvalid hpts
  set Ev := (ps (mGrpOf J gs j, ptsOf J j)).2.eval xs with hEvdef
  have hdec : (mGrpOf J gs j).gens.map (decPerm (mGrpOf J gs j).m) = xs.map (pairHomL hb hbn) :=
    map_decPerm_of_forall₂ hgens
  have hEvρ : (ps (mGrpOf J gs j, ptsOf J j)).2.eval ((mGrpOf J gs j).gens.map (decPerm (mGrpOf J gs j).m)) =
      Ev.map (pairHomL hb hbn) := by
    rw [hdec]
    exact SLP.eval_map (pairHomL hb hbn) xs (ps (mGrpOf J gs j, ptsOf J j)).2
  have hGρ : (mGrpOf J gs j).G = (Subgroup.closure {x | x ∈ xs}).map (pairHomL hb hbn) := by
    show genGroup (n1Of J + n2Of J j) (mGensOf J gs j) = _
    rw [genGroup, MonoidHom.map_closure]
    congr 1
    ext σ
    constructor
    · rintro ⟨l, hl, hσ⟩
      obtain ⟨τ, hτ, hlτ⟩ := forall₂_mem_left hgens hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hτ
      exact ⟨x, hx, (hσ.unique hlτ).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨l, hl, hlx⟩ := forall₂_mem_right hgens (List.mem_map_of_mem hx)
      exact ⟨l, hl, hlx⟩
  have hEv : ∀ x, x ∈ Subgroup.closure {x | x ∈ Ev} ↔
      x ∈ Subgroup.closure {x | x ∈ xs} ∧ x.2 = 1 := by
    intro x
    have hmap : Subgroup.closure {h | h ∈ Ev.map (pairHomL hb hbn)} =
        (Subgroup.closure {x | x ∈ Ev}).map (pairHomL hb hbn) := by
      rw [MonoidHom.map_closure]
      congr 1
      ext σ
      simp
    have h1 : pairHomL hb hbn x ∈ Subgroup.closure {h | h ∈ Ev.map (pairHomL hb hbn)} ↔
        x ∈ Subgroup.closure {x | x ∈ Ev} := by
      rw [hmap]
      exact ⟨fun ⟨y, hy, hyx⟩ => pairHomL_injective hb hbn hyx ▸ hy, fun h => ⟨x, h, rfl⟩⟩
    rw [← h1, ← SetLike.mem_coe, ← hEvρ, hcl]
    show (pairHomL hb hbn x ∈ (mGrpOf J gs j).G ∧ _) ↔ _
    rw [hGρ]
    exact and_congr ⟨fun ⟨y, hy, hyx⟩ => pairHomL_injective hb hbn hyx ▸ hy,
      fun h => ⟨x, h, rfl⟩⟩ (pairHomL_fixes_iff hb hbn x)
  -- the evaluated first components
  have hid : IsLift (pOf J) (dOf J) (idMatL (dOf J)) 1 := by
    show matLin (pOf J) (dOf J) (idMatL (dOf J)) = _
    rw [matLin, idMatL_dec, Matrix.toLin'_one]
    rfl
  have hlifts : List.Forall₂ (IsLift (pOf J) (dOf J)) (mLiftsOf J gs j) (xs.map Prod.fst) := by
    have h1 : List.Forall₂ (IsLift (pOf J) (dOf J)) gs
        ((esK.map fun e : stOf J j => ((e : GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))),
          psiOf hS hj e)).map Prod.fst) := by
      rw [List.map_map, List.forall₂_map_right_iff]
      exact hesK
    have h2 : List.Forall₂ (IsLift (pOf J) (dOf J)) ((ysOf J j).map fun _ => idMatL (dOf J))
        ((zsG.map fun z => ((1 : GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))), z)).map
          Prod.fst) := by
      have h3 := forall₂_const_map hzsG (idMatL (dOf J))
        (1 : GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))) hid
      have e : (zsG.map fun z => ((1 : GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))), z)).map
          Prod.fst = zsG.map fun _ => (1 : GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))) := by
        rw [List.map_map]; rfl
      rw [e]
      exact h3
    have h4 := List.rel_append h1 h2
    rw [mLiftsOf, hxs, pairsOf, List.map_append]
    exact h4
  have hraw := matOpsF_evalL_spec hlifts (ps (mGrpOf J gs j, ptsOf J j)).2
  have hfst : (ps (mGrpOf J gs j, ptsOf J j)).2.eval (xs.map Prod.fst) = Ev.map Prod.fst := by
    have := SLP.eval_map (MonoidHom.fst (GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J)))
      (GLin (ZMod (pOf J)) (Vec (pOf J) (nOf J j)))) xs (ps (mGrpOf J gs j, ptsOf J j)).2
    exact this
  rw [hfst] at hraw
  have hEvxs : ∀ x ∈ Ev, x ∈ Subgroup.closure {x | x ∈ xs} := SLP.eval_mem_closure xs (ps (mGrpOf J gs j, ptsOf J j)).2
  refine ⟨Ev.map Prod.fst, hraw, ?_, fun g => ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨k, hk, z, -, rfl⟩ := closure_pairs_le_norm hnorm (hEvxs x hx)
    have hk' : (k : GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))) ∈ matGroup (pOf J) (dOf J) gs := by
      rw [← hclK]; exact ⟨k, hk, rfl⟩
    have hGH : matGroup (pOf J) (dOf J) gs ≤ J.base.base.H := by
      rw [hG0, Subgroup.closure_le]
      exact fun e he => hes0H e he
    exact hGH hk'
  · have hcl1 : Subgroup.closure {e | e ∈ Ev.map Prod.fst} =
        (Subgroup.closure {x | x ∈ Ev}).map (MonoidHom.fst _ _) := by
      rw [MonoidHom.map_closure]
      congr 1
      ext e
      simp
    rw [hcl1]
    have step1 : g ∈ (Subgroup.closure {x | x ∈ Ev}).map (MonoidHom.fst _ _) ↔
        ∃ x ∈ Subgroup.closure {x | x ∈ xs}, x.2 = 1 ∧ x.1 = g := by
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ((hEv x).1 hx).1, ((hEv x).1 hx).2, rfl⟩
      · rintro ⟨x, hx, h2, rfl⟩
        exact ⟨x, (hEv x).2 ⟨hx, h2⟩, rfl⟩
    rw [step1, pairs_stab_iff_norm hnorm g]
    have hLK := localS_blockKer J.base.base.H J.base.flag hS c₀ J.loc j hj hloc
    rw [hZS]
    constructor
    · rintro ⟨k, hk, rfl, hψ⟩
      refine ⟨by rw [← hclK]; exact ⟨k, hk, rfl⟩, ?_⟩
      obtain ⟨l, hl, hlk⟩ := exists_localS_of_mem_sbar hS hj hloc hψ
      have hker : l⁻¹ * k ∈ (psiOf hS hj).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hlk, inv_mul_cancel]
      rw [LC.stabHom_ker, Subgroup.mem_subgroupOf] at hker
      have := (localS J.base.base.H J.base.flag J.loc j).mul_mem hl (hLK.1 hker)
      simpa using this
    · rintro ⟨hg, hl⟩
      rw [← hclK] at hg
      obtain ⟨k, hk, rfl⟩ := hg
      exact ⟨k, hk, rfl, mem_sbar_of_localS hS hj hloc hl k.2⟩

/-! ### Assembly -/

theorem opc_le_nblk {c₀ : ℕ} {J : LinksInst} (hJ : J.Valid c₀) :
    opc J.base.base.H ≤ J.base.base.H ⊓ nblk (pOf J) (dOf J) J.base.base.H J.base.flag := by
  obtain ⟨⟨hV, hS⟩, -, -⟩ := hJ
  have : Fact (pOf J).Prime := ⟨hV.prime⟩
  intro o ho
  refine ⟨opc_le _ ho, Subgroup.mem_iInf.2 fun s => ?_⟩
  have := flag_opc_le_blockKer J.base.base.H J.base.flag hS s s.2 ho
  exact ⟨this.1, this.2.1⟩

/-- **`nGens` generates `H ∩ N_blk`** modulo `O_p(H)`. -/
theorem nGens_spec {ps : PermGrp × List ℕ → ElemsOut} (hps : PSSpec ps)
    {sc : PermGrp → List ℕ} (hsc : SCSpec sc) {c₀ : ℕ} {J : LinksInst} (hJ : J.Valid c₀) :
    LiftsOK (pOf J) (dOf J) J.base.base.H (nGens J ps sc) ∧
      ∀ g, g ∈ liftGroup J.base.base.H (nGens J ps sc) ↔
        g ∈ J.base.base.H ∧ g ∈ nblk (pOf J) (dOf J) J.base.base.H J.base.flag := by
  obtain ⟨es, hes, hesH, hiff⟩ := nRaw_spec hps hJ
  have hV := hJ.1.1
  have : Fact (pOf J).Prime := ⟨hV.prime⟩
  obtain ⟨hlifts, hmat⟩ := compress_spec hsc hV.budget hes hesH
  refine ⟨hlifts, fun g => ?_⟩
  have hO := opc_le_nblk hJ
  show g ∈ matGroup (pOf J) (dOf J) (compress sc (pOf J) (dOf J) (bdOf J) (nRaw J ps)) ⊔
    opc J.base.base.H ↔ _
  rw [hmat]
  constructor
  · intro hg
    have hle : Subgroup.closure {e | e ∈ es} ⊔ opc J.base.base.H ≤
        J.base.base.H ⊓ nblk (pOf J) (dOf J) J.base.base.H J.base.flag :=
      sup_le (fun x hx => (hiff x).1 hx) hO
    exact hle hg
  · intro hg
    exact Subgroup.mem_sup_left ((hiff g).2 hg)

/-- **One block**: `mStep` keeps the elements of `⟨gs⟩·O_p(H)` lying in `Ŝ_j`. -/
theorem mStep_spec {ps : PermGrp × List ℕ → ElemsOut} (hps : PSSpec ps)
    {sc : PermGrp → List ℕ} (hsc : SCSpec sc) {c₀ : ℕ} {J : LinksInst} (hJ : J.Valid c₀)
    {gs : List FMat} (hgs : LiftsOK (pOf J) (dOf J) J.base.base.H gs)
    (hle : liftGroup J.base.base.H gs ≤ nblk (pOf J) (dOf J) J.base.base.H J.base.flag) {j : ℕ}
    (hj : j < FlagOut.t J.base.flag) :
    LiftsOK (pOf J) (dOf J) J.base.base.H (mStep ps sc J gs j) ∧
      ∀ g, g ∈ liftGroup J.base.base.H (mStep ps sc J gs j) ↔
        g ∈ liftGroup J.base.base.H gs ∧ g ∈ localS J.base.base.H J.base.flag J.loc j := by
  obtain ⟨es, hes, hesH, hiff⟩ := mRawOf_spec hps hJ hgs hle hj
  obtain ⟨⟨hV, hS⟩, -, hlocs⟩ := hJ
  have : Fact (pOf J).Prime := ⟨hV.prime⟩
  obtain ⟨hlifts, hmat⟩ := compress_spec hsc hV.budget hes hesH
  refine ⟨hlifts, fun g => ?_⟩
  have hLK := localS_blockKer J.base.base.H J.base.flag hS c₀ J.loc j hj (hlocs j hj)
  have hOl : opc J.base.base.H ≤ localS J.base.base.H J.base.flag J.loc j := fun o ho =>
    hLK.1 (flag_opc_le_blockKer J.base.base.H J.base.flag hS j hj ho)
  have hGH : matGroup (pOf J) (dOf J) gs ≤ J.base.base.H := by
    intro x hx
    obtain ⟨M, hM⟩ : ∃ es0 : List (GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))),
        List.Forall₂ (IsLift (pOf J) (dOf J)) gs es0 ∧ ∀ e ∈ es0, e ∈ J.base.base.H :=
      exists_forall₂_lifts hgs
    rw [matGroup_eq_closure hM.1] at hx
    exact (Subgroup.closure_le _).2 (fun e he => hM.2 e he) hx
  show g ∈ matGroup (pOf J) (dOf J) (compress sc (pOf J) (dOf J) (bdOf J) (mRawOf J ps gs j)) ⊔
    opc J.base.base.H ↔ _
  rw [hmat]
  constructor
  · intro hg
    have hle' : Subgroup.closure {e | e ∈ es} ⊔ opc J.base.base.H ≤
        liftGroup J.base.base.H gs ⊓ localS J.base.base.H J.base.flag J.loc j :=
      sup_le (fun x hx => ⟨Subgroup.mem_sup_left ((hiff x).1 hx).1, ((hiff x).1 hx).2⟩)
        (le_inf le_sup_right hOl)
    exact hle' hg
  · rintro ⟨hg, hl⟩
    obtain ⟨a, ha, o, ho, rfl⟩ := (mem_sup_iff_of_normalizes fun a ha n hn =>
      opc_conj J.base.base.H a (hGH ha) n hn).1 hg
    have hal : a ∈ localS J.base.base.H J.base.flag J.loc j := by
      have := (localS J.base.base.H J.base.flag J.loc j).mul_mem hl
        ((localS J.base.base.H J.base.flag J.loc j).inv_mem (hOl ho))
      simpa using this
    exact Subgroup.mul_mem_sup ((hiff a).2 ⟨ha, hal⟩) ho

/-- **The fold over the blocks.** -/
theorem mFold_spec {ps : PermGrp × List ℕ → ElemsOut} (hps : PSSpec ps)
    {sc : PermGrp → List ℕ} (hsc : SCSpec sc) {c₀ : ℕ} {J : LinksInst} (hJ : J.Valid c₀) :
    ∀ (js : List ℕ) (gs : List FMat), LiftsOK (pOf J) (dOf J) J.base.base.H gs →
      liftGroup J.base.base.H gs ≤ nblk (pOf J) (dOf J) J.base.base.H J.base.flag →
      (∀ j ∈ js, j < FlagOut.t J.base.flag) →
      LiftsOK (pOf J) (dOf J) J.base.base.H (js.foldl (mStep ps sc J) gs) ∧
      ∀ g, g ∈ liftGroup J.base.base.H (js.foldl (mStep ps sc J) gs) ↔
        g ∈ liftGroup J.base.base.H gs ∧ ∀ j ∈ js, g ∈ localS J.base.base.H J.base.flag J.loc j := by
  intro js
  induction js with
  | nil => intro gs hgs _ _; exact ⟨hgs, fun g => by simp⟩
  | cons j js ih =>
    intro gs hgs hle hjs
    obtain ⟨h1, h2⟩ := mStep_spec hps hsc hJ hgs hle (hjs j List.mem_cons_self)
    have hle' : liftGroup J.base.base.H (mStep ps sc J gs j) ≤
        nblk (pOf J) (dOf J) J.base.base.H J.base.flag := fun g hg => hle ((h2 g).1 hg).1
    obtain ⟨h3, h4⟩ := ih _ h1 hle' fun j' hj' => hjs j' (List.mem_cons_of_mem _ hj')
    refine ⟨h3, fun g => ?_⟩
    rw [List.foldl_cons, h4, h2]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

/-- **`mblkAlg` computes `M_blk`.** -/
theorem mblkAlg_spec {ps : PermGrp × List ℕ → ElemsOut} (hps : PSSpec ps)
    {sc : PermGrp → List ℕ} (hsc : SCSpec sc) {c₀ : ℕ} {J : LinksInst} (hJ : J.Valid c₀) :
    LiftsOK (pOf J) (dOf J) J.base.base.H (mblkAlg ps sc J) ∧
      liftGroup J.base.base.H (mblkAlg ps sc J) = mblk J.base.base.H J.base.flag J.loc := by
  obtain ⟨hn1, hn2⟩ := nGens_spec hps hsc hJ
  have hle : liftGroup J.base.base.H (nGens J ps sc) ≤
      nblk (pOf J) (dOf J) J.base.base.H J.base.flag := fun g hg => ((hn2 g).1 hg).2
  obtain ⟨h1, h2⟩ := mFold_spec hps hsc hJ (List.range (tOf J)) _ hn1 hle
    fun j hj => List.mem_range.1 hj
  refine ⟨h1, ?_⟩
  have hMH := mblk_le hJ.1 hJ.2.2
  ext g
  rw [mblkAlg, h2, hn2]
  constructor
  · rintro ⟨⟨-, hn⟩, hl⟩
    exact Subgroup.mem_inf.2 ⟨hn, Subgroup.mem_iInf.2 fun s => hl s (List.mem_range.2 s.2)⟩
  · intro hg
    obtain ⟨hn, hl⟩ := Subgroup.mem_inf.1 hg
    exact ⟨⟨hMH hg, hn⟩, fun j hj =>
      Subgroup.mem_iInf.1 hl ⟨j, List.mem_range.1 hj⟩⟩

end GroupIso.MatrixGroup.LCLinks
