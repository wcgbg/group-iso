import GroupIso.Deg2.Alg.PolyTime
import GroupIso.Deg2.Alg.Correct
import GroupIso.Deg2.Alg2.FibSize
import GroupIso.Algo.Budget

/-!
# Coset representatives of a subgroup of bounded index

`transport:joint-core` ("breadth-first coset enumeration in
`J/D`, using constructive membership in `D`, lists all coset representatives"). For permutation
groups `K = ⟨gK⟩ ≤ H = ⟨gens⟩ ≤ Sym(m)` with `[H : K] ≤ N`, `N` in unary: start from the
identity, and as long as some product `g r` of a generator `g` and a listed `r` lies in a new left
coset `g r K`, add it (membership tests `r'⁻¹ g r ∈ K` by `Cited.sims71_membership`). The listed
elements lie in distinct cosets, so there are at most `N` additions; when no coset is new, the
listed cosets are closed under left multiplication by the generators, hence cover the finite
group `H`.

* `cosReps memb (m, gens, gK, N)`: the enumeration, a `loopFuel` loop with fuel `N`.
* `cosReps_polyTime`, `cosReps_ok`: polynomial time and correctness.
-/

namespace GroupIso.Deg2.R4

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-- **The specification of a coset enumeration**: listed elements `l` of `H = ⟨gens⟩` whose left
cosets `l K` cover `H`, for `K = ⟨gK⟩`. -/
def CosetsOK (m : ℕ) (gens gK out : List (List ℕ)) : Prop :=
  (∀ l ∈ out, ∃ σ, PermRep m l σ ∧ σ ∈ genGroup m gens) ∧
    ∀ g ∈ genGroup m gens, ∃ l ∈ out, ∃ σ, PermRep m l σ ∧ σ⁻¹ * g ∈ genGroup m gK

/-- The parameters `(m, gens, gK)` of the enumeration. -/
abbrev CosPar : Type := ℕ × List (List ℕ) × List (List ℕ)

/-- The encoding of the parameters. -/
abbrev encCosPar : CosPar ↪ List Bool := encPair encUnary (encPair encPermLs encPermLs)

/-- The encoding of the inputs `(m, gens, gK, N)`. -/
noncomputable abbrev encCosIn : ℕ × List (List ℕ) × List (List ℕ) × ℕ ↪ List Bool :=
  encPair encUnary (encPair encPermLs (encPair encPermLs encUnary))

section Defs

variable (memb : PermGrp × List ℕ → Option SLP)

/-- Membership of a listed permutation in `⟨gK⟩`, by `Cited.sims71_membership`. -/
def inSub (m : ℕ) (gK : List (List ℕ)) (c : List ℕ) : Bool := (memb (⟨m, gK⟩, c)).isSome

/-- The candidates `g r`, for generators `g` and listed `r`. -/
def cands (par : CosPar) (reps : List (List ℕ)) : List (List ℕ) :=
  par.2.1.flatMap fun g => reps.map fun r => permMulL par.1 g r

/-- `c` lies in no listed coset `r K`. -/
def isNewC (par : CosPar) (reps : List (List ℕ)) (c : List ℕ) : Bool :=
  reps.all fun r => !inSub memb par.1 par.2.2 (permMulL par.1 (permInvL par.1 r) c)

/-- The first candidate in a new coset. -/
def newC (par : CosPar) (reps : List (List ℕ)) : Option (List ℕ) :=
  (cands par reps).find? (isNewC memb par reps)

/-- No candidate lies in a new coset. -/
def cosDone (par : CosPar) (reps : List (List ℕ)) : Bool := (newC memb par reps).isNone

/-- Add the first candidate in a new coset. -/
def cosStep (par : CosPar) (reps : List (List ℕ)) : List (List ℕ) :=
  reps ++ [(newC memb par reps).getD []]

/-- **The coset enumeration**: at most `N` additions, starting from the identity. -/
def cosReps (x : ℕ × List (List ℕ) × List (List ℕ) × ℕ) : List (List ℕ) :=
  loopFuel (cosDone memb (x.1, x.2.1, x.2.2.1)) (cosStep memb (x.1, x.2.1, x.2.2.1)) x.2.2.2
    [idL x.1]

end Defs

/-! ### Polynomial time of the steps -/

section PolyTime

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
include hmembPT

theorem inSub_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List (List ℕ)) × List ℕ => inSub memb x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encPermLs) encPermL) encBool := by
  have hmk : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp))
      (encPair encUnary encPermLs) PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h1 : ComputableInPolyTime (fun x : (ℕ × List (List ℕ)) × List ℕ =>
      memb (⟨x.1.1, x.1.2⟩, x.2)) (encPair (encPair encUnary encPermLs) encPermL)
      (encOption SLP.enc) :=
    hmembPT.comp (g := fun x : (ℕ × List (List ℕ)) × List ℕ => ((⟨x.1.1, x.1.2⟩ : PermGrp), x.2))
      ((hmk.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.optionIsSome h1

theorem inSub_polyTime' {γ : Type} {enc : γ ↪ List Bool} {m : γ → ℕ} {gK : γ → List (List ℕ)}
    {c : γ → List ℕ} (hm : ComputableInPolyTime m enc encUnary)
    (hgK : ComputableInPolyTime gK enc encPermLs) (hc : ComputableInPolyTime c enc encPermL) :
    ComputableInPolyTime (fun y => inSub memb (m y) (gK y) (c y)) enc encBool :=
  (inSub_polyTime hmembPT).comp (g := fun y => ((m y, gK y), c y)) ((hm.prod hgK).prod hc)

omit hmembPT in
theorem cands_polyTime : ComputableInPolyTime (fun p : CosPar × List (List ℕ) => cands p.1 p.2)
    (encPair encCosPar encPermLs) encPermLs := by
  unfold cands
  polytime

theorem isNewC_polyTime : ComputableInPolyTime
    (fun x : (CosPar × List (List ℕ)) × List ℕ => isNewC memb x.1.1 x.1.2 x.2)
    (encPair (encPair encCosPar encPermLs) encPermL) encBool := by
  have h : ComputableInPolyTime
      (fun x : ((CosPar × List (List ℕ)) × List ℕ) × List ℕ =>
        !inSub memb x.1.1.1.1 x.1.1.1.2.2 (permMulL x.1.1.1.1 (permInvL x.1.1.1.1 x.2) x.1.2))
      (encPair (encPair (encPair encCosPar encPermLs) encPermL) encPermL) encBool := by
    have := inSub_polyTime' hmembPT (enc := encPair (encPair (encPair encCosPar encPermLs)
      encPermL) encPermL) (m := fun x => x.1.1.1.1) (gK := fun x => x.1.1.1.2.2)
      (c := fun x => permMulL x.1.1.1.1 (permInvL x.1.1.1.1 x.2) x.1.2) (by polytime)
      (by polytime) (by polytime)
    clear hmembPT
    polytime
  unfold isNewC
  exact ComputableInPolyTime.allWith h (par := fun x => x) (list := fun x => x.1.2)
    ComputableInPolyTime.id' (by clear h hmembPT; polytime)

theorem newC_polyTime : ComputableInPolyTime (fun p : CosPar × List (List ℕ) => newC memb p.1 p.2)
    (encPair encCosPar encPermLs) (encOption encPermL) := by
  have h := isNewC_polyTime hmembPT
  have hc := cands_polyTime
  unfold newC
  exact ComputableInPolyTime.findWith h ComputableInPolyTime.id' hc

theorem cosDone_polyTime : ComputableInPolyTime
    (fun p : CosPar × List (List ℕ) => cosDone memb p.1 p.2) (encPair encCosPar encPermLs)
    encBool := by
  have h := newC_polyTime hmembPT
  have e : (fun p : CosPar × List (List ℕ) => cosDone memb p.1 p.2) =
      fun p => !(newC memb p.1 p.2).isSome := by
    funext p; unfold cosDone; cases newC memb p.1 p.2 <;> rfl
  rw [e]
  exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome h)

theorem cosStep_polyTime : ComputableInPolyTime
    (fun p : CosPar × List (List ℕ) => cosStep memb p.1 p.2) (encPair encCosPar encPermLs)
    encPermLs := by
  have h := newC_polyTime hmembPT
  unfold cosStep
  clear hmembPT
  polytime

end PolyTime

/-! ### Correctness -/

section Correct

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))
include hmemb

/-- The membership test is correct on listed permutations. -/
theorem inSub_iff {m : ℕ} {gK : List (List ℕ)} (hgK : PermsOK m gK) {c : List ℕ}
    {σ : Equiv.Perm (Fin m)} (hc : PermRep m c σ) :
    inSub memb m gK c = true ↔ σ ∈ genGroup m gK := by
  have hspec := hmemb ⟨m, gK⟩ c hgK ⟨σ, hc⟩
  unfold inSub
  rcases h : memb (⟨m, gK⟩, c) with _ | P
  · rw [h] at hspec
    have : σ ∉ genGroup m gK := by
      rw [← decPerm_eq hc]; exact hspec
    simp [this]
  · rw [h] at hspec
    obtain ⟨-, hs, hrel, heval⟩ := hspec
    obtain ⟨τ, rfl⟩ : ∃ τ, hs = [τ] := by
      rcases hrel with _ | ⟨hτ, hnil⟩
      cases hnil
      exact ⟨_, rfl⟩
    have hτ : PermRep m c τ := by
      rcases hrel with _ | ⟨hτ, -⟩; exact hτ
    rw [hτ.unique hc] at heval
    have hmem := SLP.eval_mem_closure _ P σ (by rw [heval]; exact List.mem_singleton_self _)
    rw [← genGroup_eq_closure_decPerm hgK] at hmem
    simp [hmem]

variable {m : ℕ} {gens gK : List (List ℕ)}

/-- The invariant of the enumeration: the identity is listed, the listed elements lie in `H`,
and they lie in distinct left cosets of `K`. -/
structure CosInv (m : ℕ) (gens gK reps : List (List ℕ)) : Prop where
  one : idL m ∈ reps
  mem : ∀ l ∈ reps, ∃ σ, PermRep m l σ ∧ σ ∈ genGroup m gens
  distinct : reps.Pairwise fun a b => (decPerm m a)⁻¹ * decPerm m b ∉ genGroup m gK

omit hmemb in
theorem cosInv_init : CosInv m gens gK [idL m] :=
  ⟨List.mem_singleton_self _, fun l hl => by
    rw [List.mem_singleton.1 hl]; exact ⟨1, permRep_idL, (genGroup m gens).one_mem⟩,
    List.pairwise_singleton _ _⟩

omit hmemb in
/-- Listed elements in distinct cosets are at most `[H : K]`. -/
theorem CosInv.length_le {reps : List (List ℕ)} (h : CosInv m gens gK reps) :
    reps.length ≤ ((genGroup m gK).subgroupOf (genGroup m gens)).index := by
  classical
  have hmem : ∀ i : Fin reps.length, decPerm m (reps.get i) ∈ genGroup m gens := fun i => by
    obtain ⟨σ, hσ, hσH⟩ := h.mem _ (List.get_mem reps i)
    rw [decPerm_eq hσ]; exact hσH
  let F : Fin reps.length → genGroup m gens ⧸ (genGroup m gK).subgroupOf (genGroup m gens) :=
    fun i => QuotientGroup.mk ⟨decPerm m (reps.get i), hmem i⟩
  have hF : Function.Injective F := by
    intro i j hij
    by_contra hne
    have hq := QuotientGroup.eq.1 hij
    rw [Subgroup.mem_subgroupOf] at hq
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hq
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact List.pairwise_iff_get.1 h.distinct i j hlt hq
    · apply List.pairwise_iff_get.1 h.distinct j i hlt
      have e : (decPerm m (reps.get j))⁻¹ * decPerm m (reps.get i) =
          ((decPerm m (reps.get i))⁻¹ * decPerm m (reps.get j))⁻¹ := by group
      rw [e]; exact (genGroup m gK).inv_mem hq
  have := Nat.card_le_card_of_injective F hF
  simpa [Subgroup.index] using this

/-- A new coset: the candidate found by `newC` lies in `H` and in no listed coset. -/
theorem newC_spec (hgens : PermsOK m gens) (hgK : PermsOK m gK) {reps : List (List ℕ)}
    (h : CosInv m gens gK reps) {c : List ℕ} (hc : newC memb (m, gens, gK) reps = some c) :
    ∃ σ, PermRep m c σ ∧ σ ∈ genGroup m gens ∧
      ∀ l ∈ reps, (decPerm m l)⁻¹ * σ ∉ genGroup m gK := by
  have hc' := List.find?_some hc
  have hmem := List.mem_of_find?_eq_some hc
  obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.1 hmem
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hcg
  obtain ⟨γ, hγ⟩ := hgens g hg
  obtain ⟨ρ, hρ, hρH⟩ := h.mem r hr
  have hcσ : PermRep m (permMulL m g r) (γ * ρ) := permRep_permMulL hγ hρ
  refine ⟨γ * ρ, hcσ, (genGroup m gens).mul_mem (mem_genGroup_of_permRep hg hγ) hρH,
    fun l hl hin => ?_⟩
  obtain ⟨τ, hτ, -⟩ := h.mem l hl
  have hall := List.all_eq_true.1 hc' l hl
  have hq : PermRep m (permMulL m (permInvL m l) (permMulL m g r)) (τ⁻¹ * (γ * ρ)) :=
    permRep_permMulL (permRep_permInvL hτ) hcσ
  rw [decPerm_eq hτ] at hin
  have := (inSub_iff hmemb hgK hq).2 hin
  simp [this] at hall

/-- **The step preserves the invariant.** -/
theorem cosInv_step (hgens : PermsOK m gens) (hgK : PermsOK m gK) {reps : List (List ℕ)}
    (h : CosInv m gens gK reps) (hd : cosDone memb (m, gens, gK) reps = false) :
    CosInv m gens gK (cosStep memb (m, gens, gK) reps) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (by
    unfold cosDone at hd; simpa [Option.isNone_iff_eq_none, ← Option.ne_none_iff_isSome] using hd)
  obtain ⟨σ, hσ, hσH, hnew⟩ := newC_spec hmemb hgens hgK h hc
  unfold cosStep
  rw [hc, Option.getD_some]
  refine ⟨List.mem_append_left _ h.one, fun l hl => ?_, ?_⟩
  · rcases List.mem_append.1 hl with hl | hl
    · exact h.mem l hl
    · rw [List.mem_singleton.1 hl]; exact ⟨σ, hσ, hσH⟩
  · refine List.pairwise_append.2 ⟨h.distinct, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.1 hb, decPerm_eq hσ]
    exact hnew a ha

/-- **At the end, the listed cosets cover `H`**: they are closed under left multiplication by
the generators, and `H` is finite. -/
theorem cover_of_done (hgK : PermsOK m gK) {reps : List (List ℕ)}
    (h : CosInv m gens gK reps) (hd : cosDone memb (m, gens, gK) reps = true) :
    ∀ g ∈ genGroup m gens, ∃ l ∈ reps, ∃ σ, PermRep m l σ ∧ σ⁻¹ * g ∈ genGroup m gK := by
  have hnone : newC memb (m, gens, gK) reps = none := by
    unfold cosDone at hd; simpa [Option.isNone_iff_eq_none] using hd
  have hold : ∀ c ∈ cands (m, gens, gK) reps, isNewC memb (m, gens, gK) reps c = false := by
    intro c hc
    have := List.find?_eq_none.1 hnone c hc
    simpa using this
  set P : Equiv.Perm (Fin m) → Prop :=
    fun x => ∃ l ∈ reps, ∃ σ, PermRep m l σ ∧ σ⁻¹ * x ∈ genGroup m gK with hP
  -- closure under left multiplication by a generator
  have hstep : ∀ l ∈ gens, ∀ γ, PermRep m l γ → ∀ y, P y → P (γ * y) := by
    rintro l hl γ hγ y ⟨r, hr, ρ, hρ, hy⟩
    have hcm : permMulL m l r ∈ cands (m, gens, gK) reps :=
      List.mem_flatMap.2 ⟨l, hl, List.mem_map.2 ⟨r, hr, rfl⟩⟩
    have hfalse := hold _ hcm
    unfold isNewC at hfalse
    obtain ⟨r', hr', hin⟩ := List.all_eq_false.1 hfalse
    obtain ⟨ρ', hρ', -⟩ := h.mem r' hr'
    have hq : PermRep m (permMulL m (permInvL m r') (permMulL m l r)) (ρ'⁻¹ * (γ * ρ)) :=
      permRep_permMulL (permRep_permInvL hρ') (permRep_permMulL hγ hρ)
    have hK : ρ'⁻¹ * (γ * ρ) ∈ genGroup m gK :=
      (inSub_iff hmemb hgK hq).1 (by simpa using hin)
    refine ⟨r', hr', ρ', hρ', ?_⟩
    have e : ρ'⁻¹ * (γ * y) = (ρ'⁻¹ * (γ * ρ)) * (ρ⁻¹ * y) := by group
    rw [e]
    exact (genGroup m gK).mul_mem hK hy
  intro g hg
  have key : ∀ x ∈ genGroup m gens, P x := by
    intro x hx
    induction hx using Subgroup.closure_induction_left with
    | one => exact ⟨idL m, h.one, 1, permRep_idL, by simp⟩
    | mul_left γ hγ y _ ihy =>
      obtain ⟨l, hl, hlγ⟩ := hγ
      exact hstep l hl γ hlγ y ihy
    | inv_mul_cancel γ hγ y _ ihy =>
      obtain ⟨l, hl, hlγ⟩ := hγ
      have hpow : ∀ k : ℕ, P (γ ^ k * y) := by
        intro k
        induction k with
        | zero => simpa using ihy
        | succ k ihk =>
          rw [pow_succ', mul_assoc]
          exact hstep l hl γ hlγ _ ihk
      have hord := orderOf_pos γ
      have e : γ⁻¹ = γ ^ (orderOf γ - 1) := by
        rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel hord,
          pow_orderOf_eq_one]
      rw [e]
      exact hpow _
  exact key g hg

/-! ### The enumeration -/

omit hmemb in
/-- The entries of a product of listed permutations are entries of the left factor, or `0`. -/
theorem mem_permMulL {m : ℕ} {σ τ : List ℕ} {e : ℕ} (he : e ∈ permMulL m σ τ) :
    e = 0 ∨ e ∈ σ := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  rw [List.getD_eq_getElem?_getD]
  rcases h : σ[τ.getD i 0]? with _ | a
  · exact Or.inl rfl
  · exact Or.inr (List.mem_of_getElem? h)

omit hmemb in
/-- An entry of a listed generator is at most the length of the input. -/
theorem entry_le_encCosIn {x : ℕ × List (List ℕ) × List (List ℕ) × ℕ} {g : List ℕ}
    (hg : g ∈ x.2.1) {e : ℕ} (he : e ∈ g) : e ≤ (encCosIn x).length := by
  have h1 : (encUnary e).length ≤ (encPermL g).length :=
    SizedListEncoding.length_elem_le g e he
  have h2 : (encPermL g).length ≤ (encPermLs x.2.1).length :=
    SizedListEncoding.length_elem_le x.2.1 g hg
  have h3 := length_le_encPair_left encPermLs (encPair encPermLs encUnary) x.2
  have h4 := length_le_encPair_right encUnary (encPair encPermLs (encPair encPermLs encUnary)) x
  simp only [encUnary_apply, List.length_replicate] at h1
  show e ≤ (encPair encUnary (encPair encPermLs (encPair encPermLs encUnary)) x).length
  omega

/-- **The coset enumeration** (`transport:joint-core`): polynomial time, and when
`K ≤ H` with `[H : K] ≤ N` it lists elements of `H` whose left cosets cover `H`. -/
theorem cosReps_spec
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (cosReps memb) encCosIn encPermLs ∧
    ∀ m gens gK N, PermsOK m gens → PermsOK m gK → genGroup m gK ≤ genGroup m gens →
      ((genGroup m gK).subgroupOf (genGroup m gens)).index ≤ N →
      CosetsOK m gens gK (cosReps memb (m, gens, gK, N)) := by
  let M : ℕ × List (List ℕ) × List (List ℕ) × ℕ → ℕ := fun x => (encCosIn x).length
  have hmM : ∀ x : ℕ × List (List ℕ) × List (List ℕ) × ℕ, x.1 ≤ M x := fun x => by
    have := length_le_encPair_left encUnary (encPair encPermLs (encPair encPermLs encUnary)) x
    simpa only [encUnary_apply, List.length_replicate] using this
  have hNM : ∀ x : ℕ × List (List ℕ) × List (List ℕ) × ℕ, x.2.2.2 ≤ M x := fun x => by
    have h1 := length_le_encPair_right encPermLs encUnary x.2.2
    have h2 := length_le_encPair_right encPermLs (encPair encPermLs encUnary) x.2
    have h3 := length_le_encPair_right encUnary (encPair encPermLs (encPair encPermLs encUnary)) x
    simp only [encUnary_apply, List.length_replicate] at h1
    exact h1.trans (h2.trans h3)
  let valid : ℕ × List (List ℕ) × List (List ℕ) × ℕ → Prop := fun x =>
    PermsOK x.1 x.2.1 ∧ PermsOK x.1 x.2.2.1 ∧
      ((genGroup x.1 x.2.2.1).subgroupOf (genGroup x.1 x.2.1)).index ≤ x.2.2.2
  let inv : ℕ × List (List ℕ) × List (List ℕ) × ℕ → ℕ → List (List ℕ) → Prop := fun x i s =>
    s.length = i + 1 ∧ (∀ l ∈ s, Alg2.BL (M x) l) ∧ (valid x → CosInv x.1 x.2.1 x.2.2.1 s)
  have hinit : ComputableInPolyTime (fun x : ℕ × List (List ℕ) × List (List ℕ) × ℕ => [idL x.1])
      encCosIn encPermLs := by
    unfold idL; polytime
  have h := loopFuelWith_spec (encIn := encCosIn) (encPar := encCosPar) (encState := encPermLs)
    (par := fun x => (x.1, x.2.1, x.2.2.1)) (budget := fun x => x.2.2.2)
    (init := fun x => [idL x.1]) (done := cosDone memb) (step := cosStep memb)
    (by polytime) (by polytime) hinit (cosDone_polyTime hmembPT) (cosStep_polyTime hmembPT)
    valid inv (fun x s => x.2.2.2 + 1 - s.length)
    (fun x => ⟨rfl, fun l hl => by
      rw [List.mem_singleton.1 hl]
      refine ⟨by simp [idL, hmM x], fun e he => ?_⟩
      simp only [idL, List.mem_range] at he
      exact (le_of_lt he).trans (hmM x), fun _ => cosInv_init⟩)
    (fun x i s _ hs hd => by
      obtain ⟨hlen, hBL, hcos⟩ := hs
      refine ⟨by simp [cosStep, hlen], fun l hl => ?_, fun hv => cosInv_step hmemb hv.1 hv.2.1
        (hcos hv) hd⟩
      unfold cosStep at hl
      rcases List.mem_append.1 hl with hl | hl
      · exact hBL l hl
      · rw [List.mem_singleton.1 hl]
        rcases hc : newC memb (x.1, x.2.1, x.2.2.1) s with _ | c
        · exact ⟨by simp, fun e he => by simp at he⟩
        · rw [Option.getD_some]
          have hmem := List.mem_of_find?_eq_some hc
          obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.1 hmem
          obtain ⟨r, -, rfl⟩ := List.mem_map.1 hcg
          refine ⟨by simp [permMulL, hmM x], fun e he => ?_⟩
          rcases mem_permMulL he with rfl | he
          · exact Nat.zero_le _
          · exact entry_le_encCosIn hg he)
    (fun x _ => by simp)
    (fun x i s hv hs hd => by
      have hstep := cosInv_step hmemb hv.1 hv.2.1 (hs.2.2 hv) hd
      have hle := hstep.length_le.trans hv.2.2
      have hlen : (cosStep memb (x.1, x.2.1, x.2.2.1) s).length = s.length + 1 := by
        simp [cosStep]
      omega)
    (size := fun x => 7 * (M x + 1) ^ 3) (PolyBounded.of_forall_le 7 3 fun _ => le_rfl)
    (fun x i s hi hs => by
      obtain ⟨hlen, hBL, -⟩ := hs
      have h1 := length_encList_le encPermL s (b := 3 * (M x + 1) ^ 2)
        fun l hl => Alg2.size_BL (hBL l hl)
      have h2 : s.length ≤ M x + 1 := by have := hNM x; omega
      have h3 : 1 ≤ (M x + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      calc (encPermLs s).length ≤ s.length * (2 * (3 * (M x + 1) ^ 2) + 1) := h1
        _ ≤ (M x + 1) * (7 * (M x + 1) ^ 2) := Nat.mul_le_mul h2 (by omega)
        _ = 7 * (M x + 1) ^ 3 := by ring)
  refine ⟨h.1, fun m gens gK N hgens hgK _ hidx => ?_⟩
  obtain ⟨⟨i, -, hinv⟩, hdone⟩ := h.2 (m, gens, gK, N)
  have hv : valid (m, gens, gK, N) := ⟨hgens, hgK, hidx⟩
  have hcos := hinv.2.2 hv
  exact ⟨hcos.mem, cover_of_done hmemb hgK hcos (hdone hv)⟩

end Correct

end GroupIso.Deg2.R4
