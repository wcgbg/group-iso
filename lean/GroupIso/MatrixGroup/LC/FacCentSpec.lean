import GroupIso.MatrixGroup.LC.FacCentBlock
import GroupIso.MatrixGroup.LC.FacDerived

/-!
# `app:matrix-links`: the central elements of the local components, correctness

* `compress_spec`: compression keeps the generated group (`Cited.sims71_succinctGens`);
* `rawOf_spec`: the evaluated pointwise stabiliser (`Cited.sims71_pointwiseStabilizer`) generates
  the elements `g ∈ ⟨gs⟩` whose block image `psiOf hS hj g` lies in the group of the listed units of the
  centre (`pairs_stab_iff`);
* `centStep_spec`: one block, from `cen_iff_comm` and `exists_fUnits_of_central`;
* `centAlg_spec`: the blocks of `js` one after the other.
-/

namespace GroupIso.MatrixGroup.LCLinks

open Matrix GroupIso.GroupIsoSec.ModAlg Equiv

variable {p : ℕ} [Fact p.Prime]

/-! ### Compression -/

theorem log_card_le' {m : ℕ} (K : Subgroup (Perm (Fin m))) : Nat.log 2 (Nat.card K) ≤ m * m := by
  have h1 : Nat.card K ≤ Nat.card (Perm (Fin m)) := K.card_le_card_group
  rw [Nat.card_perm, Nat.card_fin] at h1
  have h2 : m ^ m ≤ 2 ^ (m * m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le m
  calc Nat.log 2 (Nat.card K) ≤ Nat.log 2 (2 ^ (m * m)) :=
        Nat.log_mono_right (h1.trans ((Nat.factorial_le_pow m).trans h2))
    _ = m * m := Nat.log_pow (by norm_num) _

theorem forall₂_getD' {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {k : ℕ} (hk : k < l₁.length) (d₁ : α) (d₂ : β) :
    R (l₁.getD k d₁) (l₂.getD k d₂) := by
  have hlen := h.length_eq
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (hlen ▸ hk)]
  exact (List.forall₂_iff_get.1 h).2 k hk (hlen ▸ hk)

/-- The specification of a succinct-generators algorithm (`Cited.sims71_succinctGens`). -/
def SCSpec (sc : PermGrp → List ℕ) : Prop := ∀ G : PermGrp, G.Valid → G.SuccinctSpec (sc G)

/-- **Compression keeps the generated group.** -/
theorem compress_spec {sc : PermGrp → List ℕ} (hsc : SCSpec sc) {d budget : ℕ}
    (hb : p ^ d ≤ budget) {H : Subgroup (GLin (ZMod p) (Vec p d))} {Ms : List FMat}
    {es : List (GLin (ZMod p) (Vec p d))} (hMs : List.Forall₂ (IsLift p d) Ms es)
    (hesH : ∀ e ∈ es, e ∈ H) :
    LiftsOK p d H (compress sc p d budget Ms) ∧
      matGroup p d (compress sc p d budget Ms) = Subgroup.closure {e | e ∈ es} := by
  set N := (allVecs p d budget).length
  set φ := vecHom (p := p) (d := d) hb
  set gens := Ms.map (vecPermL p d budget)
  have hperms : List.Forall₂ (PermRep N) gens (es.map φ) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hMs.imp fun _ _ h => vecPermL_rep hb h
  have hvalid : PermGrp.Valid ⟨N, gens⟩ := fun l hl => by
    obtain ⟨σ, -, hσ⟩ := forall₂_mem_left hperms hl
    exact ⟨σ, hσ⟩
  obtain ⟨hidx, hlen, hcl⟩ := hsc ⟨N, gens⟩ hvalid
  set ks := sc ⟨N, gens⟩
  have htake : ks.take (N * N) = ks := List.take_of_length_le (hlen.trans (log_card_le' _))
  have hks : ∀ k ∈ ks, k < Ms.length := fun k hk => by simpa [gens] using hidx k hk
  have hlenE := hMs.length_eq
  have hmem : ∀ k ∈ ks, es.getD k 1 ∈ es := fun k hk => by
    rw [List.getD_eq_getElem _ _ (hlenE ▸ hks k hk)]
    exact List.getElem_mem _
  have hcomp : compress sc p d budget Ms = ks.map fun k => normF p d (Ms.getD k []) := by
    show (ks.take (N * N)).map _ = _
    rw [htake]
  have hout : List.Forall₂ (IsLift p d) (compress sc p d budget Ms)
      (ks.map fun k => es.getD k 1) := by
    rw [hcomp, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun k hk => isLift_normF (forall₂_getD' hMs (hks k hk) [] 1)
  refine ⟨fun M hM => ?_, ?_⟩
  · rw [hcomp] at hM
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hM
    exact liftsOK_normF_of_isLift (forall₂_getD' hMs (hks k hk) [] 1) (hesH _ (hmem k hk))
  · rw [matGroup_eq_closure hout]
    apply Subgroup.map_injective (vecHom_injective hb)
    rw [MonoidHom.map_closure, MonoidHom.map_closure]
    have h1 : φ '' {e | e ∈ ks.map fun k => es.getD k 1} =
        {g | ∃ i ∈ ks, decPerm N (gens.getD i []) = g} := by
      ext g
      simp only [Set.mem_image, List.mem_map]
      constructor
      · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        refine ⟨k, hk, ?_⟩
        have := forall₂_getD' hperms (by simpa [gens] using hks k hk) [] 1
        rw [decPerm_eq this, ← map_one φ, List.getD_map]
      · rintro ⟨k, hk, rfl⟩
        refine ⟨es.getD k 1, ⟨k, hk, rfl⟩, ?_⟩
        have := forall₂_getD' hperms (by simpa [gens] using hks k hk) [] 1
        rw [decPerm_eq this, ← map_one φ, List.getD_map]
    have h2 : genGroup N gens = Subgroup.closure (φ '' {e | e ∈ es}) := by
      rw [genGroup]
      congr 1
      ext σ
      constructor
      · rintro ⟨l, hl, hσ⟩
        obtain ⟨τ, hτ, hlτ⟩ := forall₂_mem_left hperms hl
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hτ
        exact ⟨e, he, (hσ.unique hlτ).symm⟩
      · rintro ⟨e, he, rfl⟩
        obtain ⟨l, hl, hle⟩ := forall₂_mem_right hperms (List.mem_map_of_mem he)
        exact ⟨l, hl, hle⟩
    rw [h1, hcl]
    exact h2

/-! ### One block -/

/-- The specification of a pointwise-stabiliser algorithm (`Cited.sims71_pointwiseStabilizer`). -/
def PSSpec (ps : PermGrp × List ℕ → ElemsOut) : Prop :=
  ∀ (I : PermGrp) (A : List ℕ), I.Valid → (∀ a ∈ A, a < I.m) →
    GensOutSpec I.m I.gens (ps (I, A)) (I.pointwiseStab A)

theorem forall₂_pmap {α β : Type*} {R : α → β → Prop} {P : β → Prop} {l₁ : List α}
    {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (hP : ∀ b ∈ l₂, P b) :
    List.Forall₂ (fun a (b : Subtype P) => R a b) l₁ (l₂.pmap Subtype.mk hP) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons hab (ih _)

theorem map_val_pmap {β : Type*} {P : β → Prop} (l : List β) (hP : ∀ b ∈ l, P b) :
    (l.pmap Subtype.mk hP).map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.pmap, List.map_cons]
    exact congrArg _ (ih _)

/-- `g` is central modulo the block kernel in the local component of block `j`. -/
abbrev CenJ (J : LinksInst) (j : ℕ) (g : GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))) : Prop :=
  CentralMod (localS J.base.base.H J.base.flag J.loc j)
    (blockKer J.base.base.H (FlagOut.L (pOf J) (dOf J) J.base.flag j)
      (FlagOut.U (pOf J) (dOf J) J.base.flag j)) g

/-- The stabiliser of block `j`. -/
abbrev stOf (J : LinksInst) (j : ℕ) : Subgroup (GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))) :=
  stabSub J.base.base.H (FlagOut.U (pOf J) (dOf J) J.base.flag j)

theorem mblk_le_localS {p d : ℕ} {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}
    {loc : List LocalOut} {j : ℕ} (hj : j < FlagOut.t o) :
    mblk H o loc ≤ localS H o loc j ⊓ stabSub H (FlagOut.U p d o j) := by
  intro g hg
  obtain ⟨hn, hl⟩ := Subgroup.mem_inf.1 hg
  exact ⟨Subgroup.mem_iInf.1 hl ⟨j, hj⟩, Subgroup.mem_iInf.1 hn ⟨j, hj⟩⟩

/-- **The evaluated pointwise stabiliser**: its outputs are lifts of elements generating the
elements of `⟨gs⟩` central modulo the block kernel in `Ŝ_j`. -/
theorem rawOf_spec {ps : PermGrp × List ℕ → ElemsOut} (hps : PSSpec ps) {c₀ : ℕ}
    {J : LinksInst} (hJ : J.Valid c₀) {gs : List FMat}
    (hgs : LiftsOK (pOf J) (dOf J) J.base.base.H gs)
    (hle : liftGroup J.base.base.H gs ≤ mblk J.base.base.H J.base.flag J.loc) {j : ℕ}
    (hj : j < FlagOut.t J.base.flag) :
    ∃ es : List (GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))),
      List.Forall₂ (IsLift (pOf J) (dOf J)) (rawOf J ps gs j) es ∧
      (∀ e ∈ es, e ∈ J.base.base.H) ∧
      ∀ g, g ∈ Subgroup.closure {e | e ∈ es} ↔
        g ∈ matGroup (pOf J) (dOf J) gs ∧ CenJ J j g := by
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
  have hmblk : ∀ g ∈ matGroup (pOf J) (dOf J) gs,
      g ∈ localS J.base.base.H J.base.flag J.loc j ∧ g ∈ stOf J j := fun g hg =>
    mblk_le_localS hj (hle (Subgroup.mem_sup_left hg))
  have hSt : ∀ e ∈ es0, e ∈ stOf J j := fun e he =>
    (hmblk e (hG0 ▸ Subgroup.subset_closure he)).2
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
  -- the units of the centre
  have hZu : ∀ Z ∈ zsOf J j, ∃ z : GLin (ZMod (pOf J)) (Vec (pOf J) (nOf J j)),
      IsLift (pOf J) (nOf J j) Z z := fun Z hZ => exists_isLift_of_isUnit (mem_fUnits hZ).1
  obtain ⟨zsG, hzsG⟩ := exists_forall₂_isLift hZu
  have hzcomm : ∀ z ∈ zsG, ∀ s ∈ sbar (pOf J) (dOf J) J.base.flag J.loc j, z * s = s * z := by
    intro z hz
    obtain ⟨Z, hZ, hZz⟩ := forall₂_mem_right hzsG hz
    obtain ⟨-, v, hv, hZv⟩ := mem_fUnits hZ
    refine comm_matGroup hZz fun y hy => ?_
    rw [hZv]
    exact ((mem_fSpan_iff _ v).1 hv).1 y hy
  have hcomm : ∀ z ∈ zsG, ∀ g ∈ Subgroup.closure {k | k ∈ esK}, z * psiOf hS hj g = psiOf hS hj g * z := by
    intro z hz g hg
    have hg' : (g : GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))) ∈ matGroup (pOf J) (dOf J) gs := by
      rw [← hclK]; exact ⟨g, hg, rfl⟩
    exact hzcomm z hz _ (mem_sbar_of_localS hS hj hloc (hmblk _ hg').1 g.2)
  -- the pairs as permutations
  set xs := pairsOf (psiOf hS hj) esK zsG with hxs
  have hgens : List.Forall₂ (PermRep (n1Of J + n2Of J j)) (gensOf J gs j)
      (xs.map (pairHomL hb hbn)) := by
    rw [gensOf, hxs, pairsOf, List.map_append]
    refine List.rel_append ?_ ?_
    · rw [List.forall₂_map_left_iff, List.map_map, List.forall₂_map_right_iff]
      exact hesK.imp fun M k hMk => pairL_rep_pair hb hbn hMk (cBlk_isLift hS hj k.2 hMk)
    · rw [List.forall₂_map_left_iff, List.map_map, List.forall₂_map_right_iff]
      exact hzsG.imp fun Z z hZz => pairL_rep_one hb hbn hZz
  have hvalid : (grpOf J gs j).Valid := fun l hl => by
    obtain ⟨σ, -, hσ⟩ := forall₂_mem_left hgens hl
    exact ⟨σ, hσ⟩
  have hpts : ∀ a ∈ ptsOf J j, a < (grpOf J gs j).m := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range.1 hi
    show n1Of J + i < n1Of J + n2Of J j
    omega
  obtain ⟨-, hcl⟩ := hps _ _ hvalid hpts
  set P := (ps (grpOf J gs j, ptsOf J j)).2 with hP
  set Ev := P.eval xs with hEvdef
  have hdec : (grpOf J gs j).gens.map (decPerm (grpOf J gs j).m) = xs.map (pairHomL hb hbn) :=
    map_decPerm_of_forall₂ hgens
  have hEvρ : P.eval ((grpOf J gs j).gens.map (decPerm (grpOf J gs j).m)) =
      Ev.map (pairHomL hb hbn) := by
    rw [hdec]
    exact SLP.eval_map (pairHomL hb hbn) xs P
  have hGρ : (grpOf J gs j).G = (Subgroup.closure {x | x ∈ xs}).map (pairHomL hb hbn) := by
    show genGroup (n1Of J + n2Of J j) (gensOf J gs j) = _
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
    show (pairHomL hb hbn x ∈ (grpOf J gs j).G ∧ _) ↔ _
    rw [hGρ]
    exact and_congr ⟨fun ⟨y, hy, hyx⟩ => pairHomL_injective hb hbn hyx ▸ hy,
      fun h => ⟨x, h, rfl⟩⟩ (pairHomL_fixes_iff hb hbn x)
  -- the evaluated first components
  have hlifts : List.Forall₂ (IsLift (pOf J) (dOf J)) (liftsOf J gs j) (xs.map Prod.fst) := by
    rw [liftsOf, hxs, pairsOf, List.map_append, List.map_map, List.map_map]
    refine List.rel_append ?_ ?_
    · rw [List.forall₂_map_right_iff]
      exact hesK
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine hzsG.imp fun _ _ _ => ?_
      show matLin (pOf J) (dOf J) (idMatL (dOf J)) = _
      rw [matLin, idMatL_dec, Matrix.toLin'_one]
      rfl
  have hraw := matOpsF_evalL_spec hlifts P
  have hfst : P.eval (xs.map Prod.fst) = Ev.map Prod.fst := by
    have := SLP.eval_map (MonoidHom.fst (GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J)))
      (GLin (ZMod (pOf J)) (Vec (pOf J) (nOf J j)))) xs P
    exact this
  rw [hfst] at hraw
  have hEvxs : ∀ x ∈ Ev, x ∈ Subgroup.closure {x | x ∈ xs} := SLP.eval_mem_closure xs P
  refine ⟨Ev.map Prod.fst, hraw, ?_, fun g => ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨k, hk, z, -, rfl⟩ := closure_pairs_le hcomm (hEvxs x hx)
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
    rw [step1, pairs_stab_iff hcomm g]
    have hcen : ∀ x ∈ Subgroup.closure {z | z ∈ zsG}, ∀ s ∈ sbar (pOf J) (dOf J) J.base.flag J.loc j,
        x * s = s * x := by
      have hle : Subgroup.closure {z | z ∈ zsG} ≤
          Subgroup.centralizer (sbar (pOf J) (dOf J) J.base.flag J.loc j : Set _) := by
        rw [Subgroup.closure_le]
        intro z hz s hs
        exact (hzcomm z hz s hs).symm
      intro x hx s hs
      exact (hle hx s hs).symm
    constructor
    · rintro ⟨k, hk, rfl, hψ⟩
      refine ⟨by rw [← hclK]; exact ⟨k, hk, rfl⟩, ?_⟩
      exact (cen_iff_comm hS hj hloc k).2 fun s hs => hcen _ hψ s hs
    · rintro ⟨hg, hc⟩
      rw [← hclK] at hg
      obtain ⟨k, hk, rfl⟩ := hg
      refine ⟨k, hk, rfl, ?_⟩
      have hk' : (k : GLin (ZMod (pOf J)) (Vec (pOf J) (dOf J))) ∈
          matGroup (pOf J) (dOf J) gs := by
        rw [← hclK]; exact ⟨k, hk, rfl⟩
      have hcx := (cen_iff_comm hS hj hloc k).1 hc
      have hxS := mem_sbar_of_localS hS hj hloc (hmblk _ hk').1 k.2
      have hys : ∀ y ∈ ysL (pOf J) (dOf J) J.base.flag J.loc j,
          ∃ s : GLin (ZMod (pOf J)) (Vec (pOf J) (nOf J j)), IsLift (pOf J) (nOf J j) y s := by
        intro y hy
        obtain ⟨s, -, hs⟩ := ysL_lifts hS hj hloc y hy
        exact ⟨_, hs⟩
      have hlenF := fVecs_length_le hys (sbar_semisimple hS hj hloc) (sbar_homogeneous hS hj hloc)
      have hbF : pOf J ^ (fVecs (pOf J) (nOf J j) (ysL (pOf J) (dOf J) J.base.flag J.loc j)).length ≤
          bdOf J :=
        (Nat.pow_le_pow_right (Fact.out : (pOf J).Prime).pos hlenF).trans hbn
      obtain ⟨Z, hZ, hZx⟩ := exists_fUnits_of_central hys hbF hxS fun s hs => hcx s hs
      obtain ⟨z, hz, hZz⟩ := forall₂_mem_left hzsG hZ
      rw [← isLift_unique hZz hZx]
      exact Subgroup.subset_closure hz

/-- The elements of a subgroup `T` normalising `N` that are central modulo `N` in `A` form a
subgroup. -/
def cenSub {G : Type*} [Group G] (T A N : Subgroup G) (hT : ∀ t ∈ T, ∀ n ∈ N, t * n * t⁻¹ ∈ N) :
    Subgroup G where
  carrier := {g | g ∈ T ∧ CentralMod A N g}
  one_mem' := ⟨T.one_mem, fun a _ => by simp [N.one_mem]⟩
  mul_mem' {x y} hx hy := by
    refine ⟨T.mul_mem hx.1 hy.1, fun a ha => ?_⟩
    have e : x * y * a * (x * y)⁻¹ * a⁻¹ =
        x * (y * a * y⁻¹ * a⁻¹) * x⁻¹ * (x * a * x⁻¹ * a⁻¹) := by group
    rw [e]
    exact N.mul_mem (hT x hx.1 _ (hy.2 a ha)) (hx.2 a ha)
  inv_mem' {x} hx := by
    refine ⟨T.inv_mem hx.1, fun a ha => ?_⟩
    have e : x⁻¹ * a * x⁻¹⁻¹ * a⁻¹ = x⁻¹ * (x * a * x⁻¹ * a⁻¹)⁻¹ * x⁻¹⁻¹ := by group
    rw [e]
    exact hT x⁻¹ (T.inv_mem hx.1) _ (N.inv_mem (hx.2 a ha))

/-- **One block**: the outputs of `centStep` are lifts generating, modulo `O_p(H)`, the elements
of `⟨gs⟩·O_p(H)` central modulo the block kernel in `Ŝ_j`. -/
theorem centStep_spec {ps : PermGrp × List ℕ → ElemsOut} (hps : PSSpec ps)
    {sc : PermGrp → List ℕ} (hsc : SCSpec sc) {c₀ : ℕ} {J : LinksInst} (hJ : J.Valid c₀)
    {gs : List FMat} (hgs : LiftsOK (pOf J) (dOf J) J.base.base.H gs)
    (hle : liftGroup J.base.base.H gs ≤ mblk J.base.base.H J.base.flag J.loc) {j : ℕ}
    (hj : j < FlagOut.t J.base.flag) :
    LiftsOK (pOf J) (dOf J) J.base.base.H (centStep ps sc J gs j) ∧
      ∀ g, g ∈ liftGroup J.base.base.H (centStep ps sc J gs j) ↔
        g ∈ liftGroup J.base.base.H gs ∧ CenJ J j g := by
  obtain ⟨es, hes, hesH, hiff⟩ := rawOf_spec hps hJ hgs hle hj
  obtain ⟨⟨hV, hS⟩, -, hlocs⟩ := hJ
  have : Fact (pOf J).Prime := ⟨hV.prime⟩
  obtain ⟨hlifts, hmat⟩ := compress_spec hsc hV.budget hes hesH
  refine ⟨hlifts, fun g => ?_⟩
  have hLK := localS_blockKer J.base.base.H J.base.flag hS c₀ J.loc j hj (hlocs j hj)
  set Ker := blockKer J.base.base.H (FlagOut.L (pOf J) (dOf J) J.base.flag j)
    (FlagOut.U (pOf J) (dOf J) J.base.flag j)
  have hKn : ∀ t ∈ liftGroup J.base.base.H gs, ∀ k ∈ Ker, t * k * t⁻¹ ∈ Ker :=
    fun t ht k hk => blockKer_conj J.base.base.H J.base.flag hS j hj
      (mblk_le_localS hj (hle ht)).2 hk
  let Z := cenSub (liftGroup J.base.base.H gs) (localS J.base.base.H J.base.flag J.loc j) Ker hKn
  have hOZ : opc J.base.base.H ≤ Z := fun o ho =>
    ⟨le_sup_right (a := matGroup (pOf J) (dOf J) gs) ho,
      centralMod_of_mem hLK.2.2 (flag_opc_le_blockKer J.base.base.H J.base.flag hS j hj ho)⟩
  have hCZ : Subgroup.closure {e | e ∈ es} ≤ Z := fun x hx =>
    ⟨Subgroup.mem_sup_left ((hiff x).1 hx).1, ((hiff x).1 hx).2⟩
  have hGH : matGroup (pOf J) (dOf J) gs ≤ J.base.base.H := by
    intro x hx
    exact mblk_le ⟨hV, hS⟩ hlocs (hle (Subgroup.mem_sup_left hx))
  show g ∈ matGroup (pOf J) (dOf J) (compress sc (pOf J) (dOf J) (bdOf J) (rawOf J ps gs j)) ⊔
    opc J.base.base.H ↔ _
  rw [hmat]
  constructor
  · intro hg
    exact (sup_le hCZ hOZ) hg
  · rintro ⟨hg, hc⟩
    obtain ⟨a, ha, o, ho, rfl⟩ := (mem_sup_iff_of_normalizes fun a ha n hn =>
      opc_conj J.base.base.H a (hGH ha) n hn).1 hg
    have hoZ := hOZ ho
    have haZ : a ∈ Z := by
      have := Z.mul_mem (show a * o ∈ Z from ⟨hg, hc⟩) (Z.inv_mem hoZ)
      simpa using this
    exact Subgroup.mul_mem_sup ((hiff a).2 ⟨ha, haZ.2⟩) ho

/-- **The algorithm `centAlg`**: the blocks of `js` one after the other. -/
theorem centAlg_spec {ps : PermGrp × List ℕ → ElemsOut} (hps : PSSpec ps)
    {sc : PermGrp → List ℕ} (hsc : SCSpec sc) {c₀ : ℕ} {J : LinksInst} (hJ : J.Valid c₀) :
    ∀ (js : List ℕ) (gs : List FMat), LiftsOK (pOf J) (dOf J) J.base.base.H gs →
      liftGroup J.base.base.H gs ≤ mblk J.base.base.H J.base.flag J.loc →
      (∀ j ∈ js, j < FlagOut.t J.base.flag) →
      LiftsOK (pOf J) (dOf J) J.base.base.H (js.foldl (centStep ps sc J) gs) ∧
      ∀ g, g ∈ liftGroup J.base.base.H (js.foldl (centStep ps sc J) gs) ↔
        g ∈ liftGroup J.base.base.H gs ∧ ∀ j ∈ js, CenJ J j g := by
  intro js
  induction js with
  | nil => intro gs hgs _ _; exact ⟨hgs, fun g => by simp⟩
  | cons j js ih =>
    intro gs hgs hle hjs
    obtain ⟨h1, h2⟩ := centStep_spec hps hsc hJ hgs hle (hjs j List.mem_cons_self)
    have hle' : liftGroup J.base.base.H (centStep ps sc J gs j) ≤
        mblk J.base.base.H J.base.flag J.loc := fun g hg => hle ((h2 g).1 hg).1
    obtain ⟨h3, h4⟩ := ih _ h1 hle' fun j' hj' => hjs j' (List.mem_cons_of_mem _ hj')
    refine ⟨h3, fun g => ?_⟩
    rw [List.foldl_cons, h4, h2]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

end GroupIso.MatrixGroup.LCLinks
