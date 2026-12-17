import GroupIso.GroupIsoSec.ModuleTransport.LiftOne
import GroupIso.GroupIsoSec.CohomTransport.Filtration.Succinct

/-!
# Succinct generators of a group of compatible pairs

`group:lifting-the-triples`, in the proof of `group:module-transport`: "The group of layer maps acts
faithfully on the disjoint union of `Ω` and their underlying vector sets, of total size at most
`|Ω| + O(a p^a)`. Keep succinct generators on this domain".

A pair `(α, g) ∈ GL(a, p) × Sym(m)` acts on `F_p^a ⊔ Ω`: the matrix on the vectors, the
permutation on the points. The vectors are numbered by their position in `allVecs` (all `p^a` of
them, since `p^a ≤ budget`), so the action is a permutation of `p^a + m` points (`pairPerm`), and
it is a faithful action (`pairHom_injective`). `Cited.sims71_succinctGens` keeps at most
`⌊log₂ |K|⌋ ≤ (p^a + m)²` of the listed pairs, and the kept pairs are put in normal form
(`succL`).
-/

namespace GroupIso.GroupIsoSec.ModAlg3

open GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.ModAlg2 GroupIso.GroupIsoSec.CohomAlg2 Matrix
  Turing.MultiTapeTM ComputableInPolyTime GroupIso.CayleyTable

/-! ### The algorithm -/

/-- The image list of `A` on the vectors, numbered by their position in `allVecs`. -/
def vecPerm (p a budget : ℕ) (A : FMat) : List ℕ :=
  (allVecs p a budget).map fun w =>
    @List.idxOf _ instBEqOfDecidableEq (mulVecF p a A w) (allVecs p a budget)

/-- The image list of a pair `(A, g)` on `F_p^a ⊔ Ω`: the vectors first, then the points. -/
def pairPerm (p a budget m : ℕ) (e : FMat × List ℕ) : List ℕ :=
  vecPerm p a budget e.1 ++ (List.range m).map fun i => (allVecs p a budget).length + e.2.getD i 0

/-- A pair in normal form. -/
def normPair (p a m : ℕ) (e : FMat × List ℕ) : FMat × List ℕ := (normM p a e.1, permOps.norm m e.2)

/-- **Succinct generators** (`group:lifting-the-triples`): the listed pairs kept by a succinct generating
set algorithm `succ` on `F_p^a ⊔ Ω`, at most `(p^a + m)²` of them, in normal form. -/
def succL (succ : PermGrp → List ℕ) (x : ModuleCompatInst × List (FMat × List ℕ)) :
    List (FMat × List ℕ) :=
  ((succ ⟨(allVecs x.1.base.p x.1.a x.1.budget).length + x.1.base.m,
      x.2.map (pairPerm x.1.base.p x.1.a x.1.budget x.1.base.m)⟩).take
    (((allVecs x.1.base.p x.1.a x.1.budget).length + x.1.base.m) *
      ((allVecs x.1.base.p x.1.a x.1.budget).length + x.1.base.m))).map
    fun k => normPair x.1.base.p x.1.a x.1.base.m (x.2.getD k ([], []))

/-! ### The faithful action on `F_p^a ⊔ Ω` -/

section Action

variable {p : ℕ} [Fact p.Prime] {a : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

/-- `GL(a, p)` acting on `F_p^a`. -/
def glPerm : GL (Fin a) (ZMod p) →* Equiv.Perm (Fin a → ZMod p) where
  toFun A :=
    { toFun := fun v => A.val *ᵥ v
      invFun := fun v => (A⁻¹).val *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec] }
  map_one' := by ext v; simp
  map_mul' A B := by ext v; simp [Matrix.mulVec_mulVec]

theorem glPerm_apply (A : GL (Fin a) (ZMod p)) (v : Fin a → ZMod p) :
    glPerm A v = A.val *ᵥ v := rfl

theorem glPerm_injective : Function.Injective (glPerm (p := p) (a := a)) := by
  intro A B h
  refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
  have := DFunLike.congr_fun h v
  simpa [Matrix.toLin'_apply, glPerm_apply] using this

omit [Fact p.Prime] in
theorem dotRow_lt (A : FMat) (i : ℕ) (v : FVec) (n : ℕ) : dotRow p A i v n < max p 1 := by
  unfold dotRow
  have key : ∀ (l : List ℕ) (init : ℕ), init < max p 1 →
      l.foldl (fun acc j => (acc + FpLA.entry p A i j * velt v j) % max p 1) init < max p 1 := by
    intro l
    induction l with
    | nil => intro init h; exact h
    | cons j l ih => intro init _; exact ih _ (Nat.mod_lt _ (by omega))
  exact key _ 0 (by omega)

theorem mulVecF_digit (A : FMat) (w : FVec) : IsDigitVec p a (mulVecF p a A w) := by
  have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  refine ⟨by simp [mulVecF], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact ⟨_, lt_of_lt_of_eq (dotRow_lt A i w a) hp, rfl⟩

variable {budget : ℕ} (hb : p ^ a ≤ budget)
include hb

theorem mem_allVecs_iff (w : FVec) : w ∈ allVecs p a budget ↔ IsDigitVec p a w :=
  (allVecs_iter budget (Fact.out : p.Prime).one_lt.le a hb).2 w

/-- The numbering of the vectors of `F_p^a` by their position in `allVecs`. -/
noncomputable def vecEquiv : Fin (allVecs p a budget).length ≃ (Fin a → ZMod p) :=
  Equiv.ofBijective (fun k => V[a] (allVecs p a budget)[k]) <| by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun y => ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := allVecs_complete hb y
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      exact ⟨⟨k, hk⟩, rfl⟩
    · rw [Fintype.card_fin]
      unfold allVecs
      rw [(allVecs_iter budget (Fact.out : p.Prime).one_lt.le a hb).1]
      simp [ZMod.card]

theorem vecEquiv_apply (k : Fin (allVecs p a budget).length) :
    vecEquiv hb k = V[a] (allVecs p a budget)[k] := rfl

/-- **The action of the pairs on `F_p^a ⊔ Ω`**, as permutations of `p^a + m` points. -/
noncomputable def pairHom (m : ℕ) :
    GL (Fin a) (ZMod p) × Equiv.Perm (Fin m) →*
      Equiv.Perm (Fin ((allVecs p a budget).length + m)) :=
  (Equiv.permCongrHom finSumFinEquiv).toMonoidHom.comp ((Equiv.Perm.sumCongrHom _ _).comp
    (MonoidHom.prodMap ((Equiv.permCongrHom (vecEquiv hb).symm).toMonoidHom.comp glPerm)
      (MonoidHom.id _)))

/-- **The action is faithful** (`group:lifting-the-triples`). -/
theorem pairHom_injective (m : ℕ) : Function.Injective (pairHom hb m) := by
  refine (Equiv.permCongrHom finSumFinEquiv).injective.comp
    (Equiv.Perm.sumCongrHom_injective.comp ?_)
  exact Function.Injective.prodMap ((Equiv.permCongrHom _).injective.comp glPerm_injective)
    Function.injective_id

/-- **The listed action**: `pairPerm` lists the permutation of a pair. -/
theorem pairPerm_rep {m : ℕ} {A : FMat} {g : List ℕ} {x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin m)}
    (hA : (M[a] A) = x.1.val) (hg : PermRep m g x.2) :
    PermRep ((allVecs p a budget).length + m) (pairPerm p a budget m (A, g)) (pairHom hb m x) := by
  refine ⟨by simp [pairPerm, vecPerm], fun t => ?_⟩
  have hφ : ∀ t, (pairHom hb m x t : ℕ) = finSumFinEquiv (Equiv.sumCongr
      ((vecEquiv hb).symm.permCongr (glPerm x.1)) x.2 (finSumFinEquiv.symm t)) := by
    intro t
    simp only [pairHom, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MonoidHom.coe_prodMap, Prod.map, MonoidHom.id_apply, Equiv.permCongrHom_coe,
      Equiv.permCongr_apply, Equiv.Perm.sumCongrHom_apply]
  by_cases ht : (t : ℕ) < (allVecs p a budget).length
  · have hs : finSumFinEquiv.symm t = Sum.inl ⟨t, ht⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      simp
    have hmem : mulVecF p a A (allVecs p a budget)[(t : ℕ)] ∈ allVecs p a budget :=
      (mem_allVecs_iff hb _).2 (mulVecF_digit A _)
    set j := @List.idxOf _ instBEqOfDecidableEq (mulVecF p a A (allVecs p a budget)[(t : ℕ)])
      (allVecs p a budget) with hjdef
    have hj : j < (allVecs p a budget).length :=
      @List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ hmem
    have hval : (pairPerm p a budget m (A, g)).getD t 0 = j := by
      rw [pairPerm, List.getD_append _ _ _ _ (by simpa [vecPerm] using ht), vecPerm,
        List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map]
    have hsymm : (vecEquiv hb).symm (x.1.val *ᵥ vecEquiv hb ⟨t, ht⟩) = ⟨j, hj⟩ := by
      have hjx : (allVecs p a budget)[j]'hj = mulVecF p a A (allVecs p a budget)[(t : ℕ)] :=
        @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _ hj
      rw [Equiv.symm_apply_eq, vecEquiv_apply, vecEquiv_apply]
      simp only [Fin.getElem_fin]
      rw [hjx, mulVecF_dec, hA]
    rw [hval, hφ, hs, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Equiv.permCongr_apply, Equiv.symm_symm, glPerm_apply, hsymm]
    rfl
  · have hs : finSumFinEquiv.symm t = Sum.inr ⟨t - (allVecs p a budget).length, by omega⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      simp
      omega
    have hval : (pairPerm p a budget m (A, g)).getD t 0 =
        (allVecs p a budget).length + g.getD (t - (allVecs p a budget).length) 0 := by
      rw [pairPerm, List.getD_append_right _ _ _ _ (by simp [vecPerm]; omega)]
      simp only [vecPerm, List.length_map]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    rw [hval, hg.2 ⟨t - (allVecs p a budget).length, by omega⟩, hφ, hs,
      Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right]
    simp [Fin.natAdd]

end Action

/-! ### Correctness -/

section Correct

theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {x : α} (hx : x ∈ l₁) : ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => simp at hx
  | cons hab _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {y : β} (hy : y ∈ l₂) : ∃ x ∈ l₁, R x y := by
  induction h with
  | nil => simp at hy
  | cons hab _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨x, hx, hxy⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem forall₂_getD {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {k : ℕ} (hk : k < l₁.length) (d₁ : α) (d₂ : β) :
    R (l₁.getD k d₁) (l₂.getD k d₂) := by
  have hlen := h.length_eq
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (hlen ▸ hk)]
  exact (List.forall₂_iff_get.1 h).2 k hk (hlen ▸ hk)

variable {succ : PermGrp → List ℕ}

/-- **Correctness of `succL`** (`group:lifting-the-triples`): the kept pairs generate the same group. -/
theorem succL_spec (hsucc : ∀ G : PermGrp, G.Valid → G.SuccinctSpec (succ G))
    (I : ModuleCompatInst) (gs : List (FMat × List ℕ)) (xs : List I.X) (hI : I.Valid)
    (hrep : List.Forall₂ I.Rep gs xs) :
    ∃ ys : List I.X, List.Forall₂ I.Rep (succL succ (I, gs)) ys ∧
      Subgroup.closure {y | y ∈ ys} = Subgroup.closure {x | x ∈ xs} := by
  have := Fact.mk hI.base.prime
  have hb : I.base.p ^ I.a ≤ I.budget := hI.budget
  set D := (allVecs I.base.p I.a I.budget).length + I.base.m
  set φ := pairHom (p := I.base.p) (a := I.a) hb I.base.m
  set perms := gs.map (pairPerm I.base.p I.a I.budget I.base.m)
  have hperms : List.Forall₂ (PermRep D) perms (xs.map φ) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hrep.imp fun e x h => pairPerm_rep hb h.1 h.2
  have hvalid : PermGrp.Valid ⟨D, perms⟩ := fun l hl => by
    obtain ⟨σ, -, hσ⟩ := forall₂_mem_left hperms hl
    exact ⟨σ, hσ⟩
  obtain ⟨hidx, hlen, hcl⟩ := hsucc ⟨D, perms⟩ hvalid
  set ks := succ ⟨D, perms⟩
  have htake : ks.take (D * D) = ks := List.take_of_length_le (hlen.trans (log_card_le _))
  have hks : ∀ k ∈ ks, k < gs.length := fun k hk => by simpa [perms] using hidx k hk
  have hrepk : ∀ k < gs.length, PermRep D (perms.getD k []) (φ (xs.getD k 1)) := by
    intro k hk
    have := forall₂_getD hperms (by simpa [perms] using hk) [] (φ 1)
    rwa [List.getD_map] at this
  refine ⟨ks.map fun k => xs.getD k 1, ?_, ?_⟩
  · show List.Forall₂ I.Rep ((ks.take (D * D)).map _) _
    rw [htake, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro k hk
    have h := forall₂_getD hrep (hks k hk) ([], []) 1
    exact ⟨by rw [normPair, normM_dec]; exact h.1, permRep_norm h.2⟩
  · apply Subgroup.map_injective (pairHom_injective hb I.base.m)
    rw [MonoidHom.map_closure, MonoidHom.map_closure]
    have h1 : φ '' {y | y ∈ ks.map fun k => xs.getD k 1} =
        {g | ∃ i ∈ ks, decPerm D (perms.getD i []) = g} := by
      ext g
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
        exact ⟨k, hk, decPerm_eq (hrepk k (hks k hk))⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨_, ⟨k, hk, rfl⟩, (decPerm_eq (hrepk k (hks k hk))).symm⟩
    have h2 : φ '' {x | x ∈ xs} = {σ | ∃ l ∈ perms, PermRep D l σ} := by
      ext σ
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨l, hl, hlx⟩ := forall₂_mem_right hperms (List.mem_map_of_mem hx)
        exact ⟨l, hl, hlx⟩
      · rintro ⟨l, hl, hσ⟩
        obtain ⟨y, hy, hly⟩ := forall₂_mem_left hperms hl
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact ⟨x, hx, hly.unique hσ⟩
    rw [h1, h2]
    exact hcl

end Correct

/-! ### Polynomial time and size -/

section PolyTime

theorem vecPerm_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat => vecPerm x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) (encList encUnary) := by
  have hbody : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × FMat) × FVec =>
      @List.idxOf _ instBEqOfDecidableEq (mulVecF q.1.1 q.1.2.1 q.1.2.2.2 q.2)
        (allVecs q.1.1 q.1.2.1 q.1.2.2.1))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encFVec)
      encUnary := by
    have h : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × FMat) × FVec =>
        (allVecs q.1.1 q.1.2.1 q.1.2.2.1, mulVecF q.1.1 q.1.2.1 q.1.2.2.2 q.2))
        (encPair (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encFVec)
        (encPair (encList encFVec) encFVec) := by
      polytime
    exact (ComputableInPolyTime.idxOf encFVec).comp h
  have hl : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × FMat => allVecs x.1 x.2.1 x.2.2.1)
      (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) (encList encFVec) := by
    polytime
  exact mapWithInput (f := fun (x : ℕ × ℕ × ℕ × FMat) (w : FVec) =>
    @List.idxOf _ instBEqOfDecidableEq (mulVecF x.1 x.2.1 x.2.2.2 w) (allVecs x.1 x.2.1 x.2.2.1))
    hl hbody

theorem pairPerm_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ) × (FMat × List ℕ) => pairPerm x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair encFMat encPermL)) (encList encUnary) := by
  have h1 : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × (FMat × List ℕ) =>
      vecPerm x.1.1 x.1.2.1 x.1.2.2.1 x.2.1)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        (encPair encFMat encPermL)) (encList encUnary) :=
    vecPerm_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × ℕ) × (FMat × List ℕ) =>
      (x.1.1, x.1.2.1, x.1.2.2.1, x.2.1)) (by polytime)
  have h2 : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × (FMat × List ℕ) =>
      (List.range x.1.2.2.2).map fun i => (allVecs x.1.1 x.1.2.1 x.1.2.2.1).length + x.2.2.getD i 0)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        (encPair encFMat encPermL)) (encList encUnary) := by
    polytime
  unfold pairPerm
  exact (ComputableInPolyTime.listAppend encUnary).comp
    (g := fun x : (ℕ × ℕ × ℕ × ℕ) × (FMat × List ℕ) => (vecPerm x.1.1 x.1.2.1 x.1.2.2.1 x.2.1,
      (List.range x.1.2.2.2).map fun i => (allVecs x.1.1 x.1.2.1 x.1.2.2.1).length +
        x.2.2.getD i 0)) (h1.prod h2)

/-- The parameters `(p, a, budget, m)` of an instance. -/
def succPar (I : ModuleCompatInst) : ℕ × ℕ × ℕ × ℕ := (I.base.p, I.a, I.budget, I.base.m)

/-- `succL` on the parameters. -/
def succCore (succ : PermGrp → List ℕ) (q : (ℕ × ℕ × ℕ × ℕ) × List (FMat × List ℕ)) :
    List (FMat × List ℕ) :=
  ((succ ⟨(allVecs q.1.1 q.1.2.1 q.1.2.2.1).length + q.1.2.2.2,
      q.2.map (pairPerm q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2)⟩).take
    (((allVecs q.1.1 q.1.2.1 q.1.2.2.1).length + q.1.2.2.2) *
      ((allVecs q.1.1 q.1.2.1 q.1.2.2.1).length + q.1.2.2.2))).map
    fun k => normPair q.1.1 q.1.2.1 q.1.2.2.2 (q.2.getD k ([], []))

theorem succL_eq (succ : PermGrp → List ℕ) (x : ModuleCompatInst × List (FMat × List ℕ)) :
    succL succ x = succCore succ (succPar x.1, x.2) := rfl

theorem normPair_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × (FMat × List ℕ) => normPair x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair encFMat encPermL))
    (encPair encFMat encPermL) := by
  unfold normPair permOps
  polytime

theorem succCore_polyTime {succ : PermGrp → List ℕ}
    (hsuccP : ComputableInPolyTime succ PermGrp.enc (encList encUnary)) :
    ComputableInPolyTime (succCore succ)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        (encList (encPair encFMat encPermL))) (encList (encPair encFMat encPermL)) := by
  let E := encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encList (encPair encFMat encPermL))
  have hperms : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × ℕ) × List (FMat × List ℕ) =>
      q.2.map (pairPerm q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2)) E (encList (encList encUnary)) :=
    mapWithInput (f := fun (q : (ℕ × ℕ × ℕ × ℕ) × List (FMat × List ℕ)) (e : FMat × List ℕ) =>
      pairPerm q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 e) (ComputableInPolyTime.snd _ _)
      (pairPerm_polyTime.comp (g := fun r : ((ℕ × ℕ × ℕ × ℕ) × List (FMat × List ℕ)) ×
        (FMat × List ℕ) => (r.1.1, r.2)) (by polytime))
  have hD : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × ℕ) × List (FMat × List ℕ) =>
      (allVecs q.1.1 q.1.2.1 q.1.2.2.1).length + q.1.2.2.2) E encUnary := by
    polytime
  have hT : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
      PermGrp.enc :=
    of_eq fun t => by simp only [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hG : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × ℕ) × List (FMat × List ℕ) =>
      (⟨(allVecs q.1.1 q.1.2.1 q.1.2.2.1).length + q.1.2.2.2,
        q.2.map (pairPerm q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2)⟩ : PermGrp)) E PermGrp.enc :=
    hT.comp (hD.prod hperms)
  have hks : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × ℕ) × List (FMat × List ℕ) =>
      (succ ⟨(allVecs q.1.1 q.1.2.1 q.1.2.2.1).length + q.1.2.2.2,
        q.2.map (pairPerm q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2)⟩).take
      (((allVecs q.1.1 q.1.2.1 q.1.2.2.1).length + q.1.2.2.2) *
        ((allVecs q.1.1 q.1.2.1 q.1.2.2.1).length + q.1.2.2.2))) E (encList encUnary) := by
    have h1 := hsuccP.comp hG
    have h2 : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × ℕ) × List (FMat × List ℕ) =>
        ((allVecs q.1.1 q.1.2.1 q.1.2.2.1).length + q.1.2.2.2) *
          ((allVecs q.1.1 q.1.2.1 q.1.2.2.1).length + q.1.2.2.2)) E encUnary := by
      polytime
    exact listTakeWithInput h1 h2
  have hbody : ComputableInPolyTime (fun r : ((ℕ × ℕ × ℕ × ℕ) × List (FMat × List ℕ)) × ℕ =>
      normPair r.1.1.1 r.1.1.2.1 r.1.1.2.2.2 (r.1.2.getD r.2 ([], [])))
      (encPair E encUnary) (encPair encFMat encPermL) := by
    have hg : ComputableInPolyTime (fun r : ((ℕ × ℕ × ℕ × ℕ) × List (FMat × List ℕ)) × ℕ =>
        r.1.2.getD r.2 ([], [])) (encPair E encUnary) (encPair encFMat encPermL) :=
      listGetDWithInput (by polytime) (ComputableInPolyTime.snd _ _) ([], [])
    have hq : ComputableInPolyTime (fun r : ((ℕ × ℕ × ℕ × ℕ) × List (FMat × List ℕ)) × ℕ =>
        (r.1.1.1, r.1.1.2.1, r.1.1.2.2.2)) (encPair E encUnary)
        (encPair encUnary (encPair encUnary encUnary)) := by
      polytime
    exact normPair_polyTime.comp (g := fun r : ((ℕ × ℕ × ℕ × ℕ) × List (FMat × List ℕ)) × ℕ =>
      ((r.1.1.1, r.1.1.2.1, r.1.1.2.2.2), r.1.2.getD r.2 ([], []))) (hq.prod hg)
  unfold succCore
  exact mapWithInput (f := fun (q : (ℕ × ℕ × ℕ × ℕ) × List (FMat × List ℕ)) (k : ℕ) =>
    normPair q.1.1 q.1.2.1 q.1.2.2.2 (q.2.getD k ([], []))) hks hbody

theorem succL_polyTime {succ : PermGrp → List ℕ}
    (hsuccP : ComputableInPolyTime succ PermGrp.enc (encList encUnary)) :
    ComputableInPolyTime (succL succ)
      (encPair ModuleCompatInst.enc (encList (encPair encFMat encPermL)))
      (encList (encPair encFMat encPermL)) := by
  have hb : ComputableInPolyTime (fun I : ModuleCompatInst => I.budget) ModuleCompatInst.enc
      encUnary := by
    have h : ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.2.2.2.2) encMCT
        encUnary := by
      polytime
    exact h.comp mc_equivTuple_polyTime
  have hpar : ComputableInPolyTime succPar ModuleCompatInst.enc
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) :=
    mc_p_polyTime.prod (mc_a_polyTime.prod (hb.prod mc_m_polyTime))
  have h := (succCore_polyTime hsuccP).comp
    (g := fun x : ModuleCompatInst × List (FMat × List ℕ) => (succPar x.1, x.2))
    ((hpar.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  exact h

theorem m_le_enc (I : ModuleCompatInst) : I.base.m ≤ (ModuleCompatInst.enc I).length := by
  have h := (le_length_mc_enc I).1
  have : I.base.m ≤ (encBaseT (I.base.p, I.base.Q, I.base.qgens, I.base.m, I.base.Γgens,
      I.base.βgens)).length := by
    simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  omega

theorem length_normPair_le (p a m : ℕ) (e : FMat × List ℕ) :
    (encPair encFMat encPermL (normPair p a m e)).length ≤
      2 * cleanMatSize p a + 2 + m * (2 * m + 1) := by
  have h1 := length_normM_le p a e.1
  have h2 : (encPermL (permOps.norm m e.2)).length ≤ m * (2 * m + 1) := by
    refine (length_encList_le encUnary _ (b := m) fun x hx => ?_).trans (by simp [permOps])
    simp only [permOps, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    simp only [encUnary_apply, List.length_replicate]
    have := Nat.mod_lt (e.2.getD i 0) (by omega : 0 < max m 1)
    omega
  simp only [normPair, length_encPair]
  omega

theorem succL_size (succ : PermGrp → List ℕ) : ∃ c k, ∀ x,
    (encList (encPair encFMat encPermL) (succL succ x)).length ≤
      c * ((ModuleCompatInst.enc x.1).length + 1) ^ k := by
  let N := fun x : ModuleCompatInst × List (FMat × List ℕ) => (ModuleCompatInst.enc x.1).length
  have hp : PolyBounded N fun x => x.1.base.p :=
    PolyBounded.mono PolyBounded.self fun x => (le_length_mc_enc x.1).2.2.2.1
  have ha : PolyBounded N fun x => x.1.a :=
    PolyBounded.mono PolyBounded.self fun x => (le_length_mc_enc x.1).2.1
  have hbud : PolyBounded N fun x => x.1.budget :=
    PolyBounded.mono PolyBounded.self fun x => (le_length_mc_enc x.1).2.2.1
  have hm : PolyBounded N fun x => x.1.base.m :=
    PolyBounded.mono PolyBounded.self fun x => m_le_enc x.1
  have hM : PolyBounded N fun x => cleanMatSize x.1.base.p x.1.a := by
    unfold cleanMatSize
    exact ha.mul (((PolyBounded.const 2).mul (ha.mul (((PolyBounded.const 2).mul
      (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1))).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1))
  have hD : PolyBounded N fun x => x.1.budget + 1 + x.1.base.m :=
    (hbud.add (PolyBounded.const 1)).add hm
  have hB : PolyBounded N fun x => (x.1.budget + 1 + x.1.base.m) * (x.1.budget + 1 + x.1.base.m) *
      (2 * (2 * cleanMatSize x.1.base.p x.1.a + 2 + x.1.base.m * (2 * x.1.base.m + 1)) + 1) :=
    (hD.mul hD).mul (((PolyBounded.const 2).mul ((((PolyBounded.const 2).mul hM).add
      (PolyBounded.const 2)).add (hm.mul (((PolyBounded.const 2).mul hm).add
        (PolyBounded.const 1))))).add (PolyBounded.const 1))
  obtain ⟨c, k, hck⟩ := hB.exists_le
  refine ⟨c, k, fun x => le_trans ?_ (hck x)⟩
  have hvl : (allVecs x.1.base.p x.1.a x.1.budget).length ≤ max x.1.budget 1 := by
    have := (allVecs_state x.1.base.p x.1.budget (List.range x.1.a)).1
    simpa [allVecs] using this
  refine (length_encList_le _ _ (b := 2 * cleanMatSize x.1.base.p x.1.a + 2 +
    x.1.base.m * (2 * x.1.base.m + 1)) fun e he => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
    exact length_normPair_le _ _ _ _
  · simp only [succL, List.length_map]
    refine (List.length_take_le _ _).trans (Nat.mul_le_mul ?_ ?_) <;> omega

end PolyTime

/-! ### The sub-step -/

/-- **Succinct generators** (`group:lifting-the-triples`): the statement of `ModAlg2.succinct_step`. The
pairs act faithfully on `F_p^a ⊔ Ω` (`pairHom_injective`); `Cited.sims71_succinctGens` keeps a
generating subset of at most `⌊log₂ |K|⌋ ≤ (p^a + m)²` of them (`log_card_le`), and the kept pairs
are put in normal form (`succL`). -/
theorem succinct_exists : ∃ succ : ModuleCompatInst × List (FMat × List ℕ) →
      List (FMat × List ℕ),
    ComputableInPolyTime succ (encPair ModuleCompatInst.enc (encList (encPair encFMat encPermL)))
      (encList (encPair encFMat encPermL)) ∧
    (∃ c k, ∀ x, (encList (encPair encFMat encPermL) (succ x)).length ≤
      c * ((ModuleCompatInst.enc x.1).length + 1) ^ k) ∧
    ∀ I gs (xs : List I.X), I.Valid → List.Forall₂ I.Rep gs xs →
      ∃ ys : List I.X, List.Forall₂ I.Rep (succ (I, gs)) ys ∧
        Subgroup.closure {y | y ∈ ys} = Subgroup.closure {x | x ∈ xs} := by
  obtain ⟨succ, hsuccP, hsucc⟩ := Cited.sims71_succinctGens
  exact ⟨succL succ, succL_polyTime hsuccP, succL_size succ, fun I gs xs hI hrep =>
    succL_spec hsucc I gs xs hI hrep⟩

end GroupIso.GroupIsoSec.ModAlg3
