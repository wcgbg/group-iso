import GroupIso.ThreeTensor.TTI2.Deep.G4.PolyOrbit

/-!
# Step T3(b): the union of the answers of the candidate cosets

`(transport:union)` (`prelim:transporter-unions`), as used at the end of Step T3(b) of Algorithm
`tensor:algorithm` (`tensor:T3`: "Combine the completed answers by `(transport:union)`"):
if a transporter `T` (a set closed under `(a, b, c) ↦ a b⁻¹ c`) is the union of sets `S_c`, each
described by an answer `o_c` (`TransOutSpec`), then the first witness `a` and, as generators of the
source stabilizer, the generators of all answers and the quotients `a⁻¹ b` of their witnesses `b`
describe `T`. The generators are replaced by a succinct generating set (at most `m²` of them,
`Deg2.Alg.compress` with `W5Deep.sgT`).

* `piecesU`, `unionGensU`, `unionOut`: the combined answer.
* `unionOut_spec`: its correctness.
* `unionOut_polyTime`: it is computed in polynomial time.

Not a numbered environment; all proved.
-/

namespace GroupIso.W16T3b

open Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg (compress compress_spec compress_polyTime permMulL permInvL permRep_permMulL
  permRep_permInvL forall₂_decPerm closure_eq_genGroup permsOK_of_forall₂ permMulL_polyTime'
  permInvL_polyTime')
open GroupIso.W5Deep (sgT sgT_ok sgT_polyTime)

/-- The nonempty answers. -/
def piecesU (os : List TransOut) : List (List ℕ × List (List ℕ)) :=
  os.flatMap fun o => o.elim [] fun x => [x]

/-- The generators of the union with witness `a`: the generators of the pieces and the quotients
`a⁻¹ b` of their witnesses `b`. -/
def unionGensU (m : ℕ) (P : List (List ℕ × List (List ℕ))) (a : List ℕ) : List (List ℕ) :=
  P.flatMap (·.2) ++ P.map fun x => permMulL m (permInvL m a) x.1

/-- **The union of the answers** (`transport:union`): emptiness if every answer is empty,
otherwise the first witness with a succinct generating set of `unionGensU`. -/
noncomputable def unionOut (m : ℕ) (os : List TransOut) : TransOut :=
  if 0 < (piecesU os).length then
    some (((piecesU os).headD ([], [])).1,
      compress sgT m (unionGensU m (piecesU os) ((piecesU os).headD ([], [])).1))
  else none

theorem mem_piecesU {os : List TransOut} {x : List ℕ × List (List ℕ)} :
    x ∈ piecesU os ↔ some x ∈ os := by
  simp only [piecesU, List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, hx⟩
    rcases o with _ | y
    · simp at hx
    · simp only [Option.elim_some, List.mem_singleton] at hx
      subst hx; exact ho
  · intro h
    exact ⟨some x, h, by simp⟩

theorem forall₂_right_mem {α' β' : Type*} {R : α' → β' → Prop} {l₁ : List α'} {l₂ : List β'}
    (h : List.Forall₂ R l₁ l₂) {b : β'} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, hR⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩

theorem forall₂_left_mem' {α' β' : Type*} {R : α' → β' → Prop} {l₁ : List α'} {l₂ : List β'}
    (h : List.Forall₂ R l₁ l₂) {a : α'} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hR⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, hR⟩

/-- **`transport:union` for answers of a covering family** (`prelim:transporter-unions`): if `T` is closed
under `(a, b, c) ↦ a b⁻¹ c`, each answer `o c` describes a subset `S c ⊆ T`, and the `S c` cover
`T ∩ G`, then `unionOut` describes `T`, with at most `m²` generators. -/
theorem unionOut_spec {m : ℕ} {G : Subgroup (Equiv.Perm (Fin m))} {T : Set (Equiv.Perm (Fin m))}
    (hT : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a * b⁻¹ * c ∈ T)
    {α : Type*} (L : List α) (o : α → TransOut) (S : α → Set (Equiv.Perm (Fin m)))
    (hS : ∀ c ∈ L, S c ⊆ T ∧ TransOutSpec G (S c) (o c))
    (hcov : ∀ g ∈ G, g ∈ T → ∃ c ∈ L, g ∈ S c) :
    TransOutSpec G T (unionOut m (L.map o)) ∧
      ∀ w gs, unionOut m (L.map o) = some (w, gs) → gs.length ≤ m * m := by
  have hpc : ∀ x ∈ piecesU (L.map o), ∃ c ∈ L, o c = some x := fun x hx => by
    obtain ⟨c, hc, he⟩ := List.mem_map.1 (mem_piecesU.1 hx)
    exact ⟨c, hc, he⟩
  -- a covered element gives a nonempty answer
  have hsome : ∀ g ∈ G, ∀ c ∈ L, g ∈ S c → ∃ x, o c = some x := by
    intro g hg c hc hgc
    rcases he : o c with _ | x
    · have := (hS c hc).2
      rw [he] at this
      exact absurd hgc (this g hg)
    · exact ⟨x, rfl⟩
  unfold unionOut
  split_ifs with hne
  · set P := piecesU (L.map o) with hPdef
    set x0 := P.headD ([], []) with hx0def
    have hx0 : x0 ∈ P := by
      rcases hP : P with _ | ⟨y, P'⟩
      · rw [hP] at hne; simp at hne
      · rw [hx0def, hP]; exact List.mem_cons_self
    obtain ⟨c0, hc0, ho0⟩ := hpc x0 hx0
    have hsp0 := (hS c0 hc0).2
    rw [ho0] at hsp0
    obtain ⟨w0, hw0, hw0G, hw0S, -⟩ := hsp0
    have hw0T : w0 ∈ T := (hS c0 hc0).1 hw0S
    -- the subgroup `{h ∈ G : w0 h ∈ T}`
    let Ug : Subgroup (Equiv.Perm (Fin m)) :=
      { carrier := {h | h ∈ G ∧ w0 * h ∈ T}
        one_mem' := ⟨G.one_mem, by rw [mul_one]; exact hw0T⟩
        mul_mem' := fun {a b} ha hb => ⟨G.mul_mem ha.1 hb.1, by
          have := hT _ ha.2 _ hw0T _ hb.2
          rwa [show w0 * a * w0⁻¹ * (w0 * b) = w0 * (a * b) by group] at this⟩
        inv_mem' := fun {a} ha => ⟨G.inv_mem ha.1, by
          have := hT _ hw0T _ ha.2 _ hw0T
          rwa [show w0 * (w0 * a)⁻¹ * w0 = w0 * a⁻¹ by group] at this⟩ }
    have hmemUg : ∀ h, h ∈ Ug ↔ h ∈ G ∧ w0 * h ∈ T := fun h => Iff.rfl
    set U := unionGensU m P x0.1 with hUdef
    -- every listed generator lies in `Ug`
    have hU : ∀ l ∈ U, ∃ σ, PermRep m l σ ∧ σ ∈ Ug := by
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨x, hx, hlx⟩ := List.mem_flatMap.1 hl
        obtain ⟨c, hc, hox⟩ := hpc x hx
        have hsp := (hS c hc).2
        rw [hox] at hsp
        obtain ⟨w, hw, hwG, hwS, gs', hgs', hgsG, hcl⟩ := hsp
        obtain ⟨σ, hσ, hR⟩ := forall₂_left_mem' hgs' hlx
        refine ⟨σ, hR, hgsG σ hσ, ?_⟩
        have hσS : w * σ ∈ S c := ((hcl σ).1 (Subgroup.subset_closure hσ)).2
        have := hT _ hw0T _ ((hS c hc).1 hwS) _ ((hS c hc).1 hσS)
        rwa [show w0 * w⁻¹ * (w * σ) = w0 * σ by group] at this
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
        obtain ⟨c, hc, hox⟩ := hpc x hx
        have hsp := (hS c hc).2
        rw [hox] at hsp
        obtain ⟨w, hw, hwG, hwS, -⟩ := hsp
        refine ⟨w0⁻¹ * w, permRep_permMulL (permRep_permInvL hw0) hw,
          G.mul_mem (G.inv_mem hw0G) hwG, ?_⟩
        rw [show w0 * (w0⁻¹ * w) = w by group]
        exact (hS c hc).1 hwS
    have hUok : GroupIso.PermsOK m U := fun l hl => by
      obtain ⟨σ, hσ, -⟩ := hU l hl; exact ⟨σ, hσ⟩
    obtain ⟨hcm, hcg, hcl⟩ := compress_spec sgT_ok hUok
    have hcok : GroupIso.PermsOK m (compress sgT m U) := fun l hl => hUok l (hcm l hl)
    have hf := forall₂_decPerm hcok
    -- the generated group is `Ug`
    have hgen : genGroup m U = Ug := by
      apply le_antisymm
      · rw [genGroup, Subgroup.closure_le]
        rintro σ ⟨l, hl, hR⟩
        obtain ⟨τ, hτ, hτU⟩ := hU l hl
        rw [hR.unique hτ]; exact hτU
      · intro h ⟨hhG, hhT⟩
        obtain ⟨c, hc, hgc⟩ := hcov _ (G.mul_mem hw0G hhG) hhT
        obtain ⟨x, hox⟩ := hsome _ (G.mul_mem hw0G hhG) c hc hgc
        have hxP : x ∈ P := mem_piecesU.2 (List.mem_map.2 ⟨c, hc, hox⟩)
        have hsp := (hS c hc).2
        rw [hox] at hsp
        obtain ⟨w, hw, hwG, -, gs', hgs', -, hcl'⟩ := hsp
        have hk : w⁻¹ * (w0 * h) ∈ Subgroup.closure {g | g ∈ gs'} := by
          rw [hcl']
          refine ⟨G.mul_mem (G.inv_mem hwG) (G.mul_mem hw0G hhG), ?_⟩
          rwa [show w * (w⁻¹ * (w0 * h)) = w0 * h by group]
        have hle : Subgroup.closure {g | g ∈ gs'} ≤ genGroup m U := by
          rw [Subgroup.closure_le]
          intro g hg
          obtain ⟨l, hl, hR⟩ := forall₂_right_mem hgs' hg
          exact Subgroup.subset_closure ⟨l, List.mem_append_left _
            (List.mem_flatMap.2 ⟨x, hxP, hl⟩), hR⟩
        have hq : w0⁻¹ * w ∈ genGroup m U :=
          Subgroup.subset_closure ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨x, hxP, rfl⟩),
            permRep_permMulL (permRep_permInvL hw0) hw⟩
        have := (genGroup m U).mul_mem hq (hle hk)
        rwa [show w0⁻¹ * w * (w⁻¹ * (w0 * h)) = h by group] at this
    refine ⟨⟨w0, hw0, hw0G, hw0T, _, hf, fun g hg => ?_, fun h => ?_⟩, fun w gs he => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      obtain ⟨σ, hσ, hσU⟩ := hU l (hcm l hl)
      rw [GroupIso.decPerm_eq hσ]; exact hσU.1
    · rw [closure_eq_genGroup hf, hcg, hgen]; exact hmemUg h
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      rw [← he.2]; exact hcl
  · refine ⟨fun h hG hT' => ?_, fun w gs he => by simp at he⟩
    obtain ⟨c, hc, hgc⟩ := hcov h hG hT'
    obtain ⟨x, hox⟩ := hsome h hG c hc hgc
    have hxP : x ∈ piecesU (L.map o) := mem_piecesU.2 (List.mem_map.2 ⟨c, hc, hox⟩)
    exact hne (List.length_pos_of_mem hxP)

theorem piecesU_polyTime : ComputableInPolyTime piecesU (encList QTMTInst.encOut)
    (encList (encPair encPermL encPermLs)) := by
  unfold piecesU
  refine flatMapWithInput (f := fun (_ : List TransOut) (o : TransOut) => o.elim [] fun x => [x])
    (by polytime) ?_
  exact optionElimWithInput (value := fun q : List TransOut × TransOut => q.2)
    (fallback := fun _ => []) (body := fun _ x => [x]) (snd _ _) (const _) (by polytime)

theorem unionGensU_polyTime : ComputableInPolyTime
    (fun z : ℕ × List (List ℕ × List (List ℕ)) × List ℕ => unionGensU z.1 z.2.1 z.2.2)
    (encPair encUnary (encPair (encList (encPair encPermL encPermLs)) encPermL)) encPermLs := by
  unfold unionGensU
  have h1 : ComputableInPolyTime
      (fun z : ℕ × List (List ℕ × List (List ℕ)) × List ℕ => z.2.1.flatMap (·.2))
      (encPair encUnary (encPair (encList (encPair encPermL encPermLs)) encPermL)) encPermLs := by
    refine flatMapWithInput (f := fun (_ : ℕ × List (List ℕ × List (List ℕ)) × List ℕ)
      (x : List ℕ × List (List ℕ)) => x.2) (by polytime) (by polytime)
  have h2 : ComputableInPolyTime
      (fun z : ℕ × List (List ℕ × List (List ℕ)) × List ℕ =>
        z.2.1.map fun x => permMulL z.1 (permInvL z.1 z.2.2) x.1)
      (encPair encUnary (encPair (encList (encPair encPermL encPermLs)) encPermL)) encPermLs := by
    refine mapWithInput (f := fun (z : ℕ × List (List ℕ × List (List ℕ)) × List ℕ)
      (x : List ℕ × List (List ℕ)) => permMulL z.1 (permInvL z.1 z.2.2) x.1) (by polytime) ?_
    exact permMulL_polyTime' (by polytime) (permInvL_polyTime' (by polytime) (by polytime))
      (by polytime)
  polytime

/-- **The union of the answers is computed in polynomial time.** -/
theorem unionOut_polyTime : ComputableInPolyTime (fun z : ℕ × List TransOut => unionOut z.1 z.2)
    (encPair encUnary (encList QTMTInst.encOut)) QTMTInst.encOut := by
  have hP := piecesU_polyTime.comp (snd encUnary (encList QTMTInst.encOut))
  have hh : ComputableInPolyTime (fun z : ℕ × List TransOut => ((piecesU z.2).headD ([], [])).1)
      (encPair encUnary (encList QTMTInst.encOut)) encPermL :=
    (fst _ _).comp (listHeadDWithInput hP (const _))
  have hg := unionGensU_polyTime.comp
    (g := fun z : ℕ × List TransOut => (z.1, piecesU z.2, ((piecesU z.2).headD ([], [])).1))
    ((fst _ _).prod (hP.prod hh))
  have hc := (compress_polyTime sgT_polyTime).comp
    (g := fun z : ℕ × List TransOut =>
      (z.1, unionGensU z.1 (piecesU z.2) ((piecesU z.2).headD ([], [])).1)) ((fst _ _).prod hg)
  have hl : ComputableInPolyTime (fun z : ℕ × List TransOut => (piecesU z.2).length)
      (encPair encUnary (encList QTMTInst.encOut)) encUnary := by polytime
  unfold unionOut
  polytime

end GroupIso.W16T3b
