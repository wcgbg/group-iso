import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group

/-!
# Orbit and kernel on the right cosets of a subgroup

The derived-group filter of the classical solver (`family:derived-filter-construction`: "Orbit and kernel
computation on the `p^{O(d)}`-element character image (Subsection `struct:permutation-operations`)
gives either emptiness or `a s_0 ker(χ|_S)`"). For a coset `a S` of an ambient group and a
subgroup `D` with a membership test, a breadth-first search over the right cosets `D a u`
(`u ∈ S`) finds an element of `a S ∩ D` and the Schreier generators of `S ∩ D`.

The algorithm is stated over an abstract type `α` of representatives with a multiplication `mul`,
an inversion `inv` and a membership test `inD`; its correctness is proved for any group `G` and
relation `Rep : α → G → Prop` compatible with them (`filt_spec`).

* `pairsN N R`: the pairs `(i, r)`, `i < N`, `r < R`, in lexicographic order;
* `bStep`, `orbit`: the search, which appends the image `t_i s_r` of the `i`-th representative
  under the `r`-th generator when its right coset is new;
* `repIdx`, `schreierG`, `filt`: the representative of a coset, the Schreier generators
  `w⁻¹ t_i s_r t_k⁻¹ w` (based at an element `w ∈ a S ∩ D`), and the answer.
-/

namespace GroupIso.W4Cl

/-- The pairs `(i, r)` with `i < N`, `r < R`, in lexicographic order. -/
def pairsN (N R : ℕ) : List (ℕ × ℕ) := (List.range (N * R)).map fun k => (k / R, k % R)

theorem length_pairsN (N R : ℕ) : (pairsN N R).length = N * R := by simp [pairsN]

theorem getElem_pairsN {N R k : ℕ} (hk : k < (pairsN N R).length) :
    (pairsN N R)[k] = (k / R, k % R) := by
  simp [pairsN]

theorem mem_pairsN {N R : ℕ} {ir : ℕ × ℕ} (h : ir ∈ pairsN N R) : ir.1 < N ∧ ir.2 < R := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
  rw [List.mem_range] at hk
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hk
  exact ⟨(Nat.div_lt_iff_lt_mul hR).2 hk, Nat.mod_lt _ hR⟩

theorem mem_pairsN_of {N R i r : ℕ} (hi : i < N) (hr : r < R) : (i, r) ∈ pairsN N R := by
  refine List.mem_map.2 ⟨i * R + r, List.mem_range.2 ?_, ?_⟩
  · calc i * R + r < i * R + R := by omega
      _ = (i + 1) * R := by ring
      _ ≤ N * R := Nat.mul_le_mul_right _ hi
  · have hR : 0 < R := by omega
    simp only [Prod.mk.injEq]
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hr, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

section Alg

variable {α : Type} [Inhabited α] (mul : α → α → α) (inv : α → α) (inD : α → Bool)

/-- The right cosets `D x` and `D t` agree: `x t⁻¹ ∈ D`. -/
def same (x t : α) : Bool := inD (mul x (inv t))

/-- The image `t_i s_r` of the `i`-th representative under the `r`-th generator. -/
def img (S L : List α) (ir : ℕ × ℕ) : α := mul (L.getD ir.1 default) (S.getD ir.2 default)

/-- One step of the search: the image of the `i`-th representative under the `r`-th generator is
appended if its right coset is new. -/
def bStep (S L : List α) (ir : ℕ × ℕ) : List α :=
  if ir.1 < L.length then
    (if L.any (same mul inv inD (img mul S L ir)) then L else L ++ [img mul S L ir])
  else L

/-- **The orbit** of the right coset `D a` under the generators `S`, by representatives; at most
`N` cosets are processed. -/
def orbit (N : ℕ) (a : α) (S : List α) : List α :=
  (pairsN N S.length).foldl (bStep mul inv inD S) [a]

/-- The index of the representative of the right coset of `x`. -/
def repIdx (L : List α) (x : α) : ℕ := L.findIdx (same mul inv inD x)

/-- The Schreier generator `w⁻¹ t_i s_r t_k⁻¹ w`, where `D t_i s_r = D t_k`. -/
def schreierG (S L : List α) (w : α) (ir : ℕ × ℕ) : α :=
  mul (mul (mul (inv w) (img mul S L ir))
    (inv (L.getD (repIdx mul inv inD L (img mul S L ir)) default))) w

/-- The answer from the orbit `L`: an element of `D` among the representatives, with the
Schreier generators based at it, or `none`. -/
def filtOf (S L : List α) : Option (α × List α) :=
  if L.findIdx inD < L.length then
    some (L.getD (L.findIdx inD) default,
      (pairsN L.length S.length).map (schreierG mul inv inD S L (L.getD (L.findIdx inD) default)))
  else none

/-- **The filter**: `a ⟨S⟩ ∩ D`, as `none` or an element and generators of `⟨S⟩ ∩ D`. -/
def filt (N : ℕ) (a : α) (S : List α) : Option (α × List α) :=
  filtOf mul inv inD S (orbit mul inv inD N a S)

/-! ### List mechanics -/

variable {mul inv inD}

theorem bStep_prefix (S L : List α) (ir : ℕ × ℕ) : L <+: bStep mul inv inD S L ir := by
  unfold bStep
  split_ifs
  · exact List.prefix_refl L
  · exact List.prefix_append L _
  · exact List.prefix_refl L

theorem bStep_of_le {S L : List α} {ir : ℕ × ℕ} (h : L.length ≤ ir.1) :
    bStep mul inv inD S L ir = L := by
  unfold bStep
  rw [ite_eq_right_iff.2 fun h' => absurd h' (by omega)]

theorem img_prefix {S L L' : List α} (h : L <+: L') {ir : ℕ × ℕ} (hi : ir.1 < L.length) :
    img mul S L ir = img mul S L' ir := by
  obtain ⟨t, rfl⟩ := h
  unfold img
  rw [List.getD_append _ _ _ _ hi]

theorem exists_same_bStep {S L : List α} {ir : ℕ × ℕ} (h : ir.1 < L.length) :
    ∃ t ∈ bStep mul inv inD S L ir, same mul inv inD (img mul S L ir) t = true ∨
      t = img mul S L ir := by
  unfold bStep
  simp only [h, ↓reduceIte]
  split_ifs with h'
  · obtain ⟨t, ht, hs⟩ := List.any_eq_true.1 h'
    exact ⟨t, ht, Or.inl hs⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), Or.inr rfl⟩

/-- The search after `k` steps. -/
def foldK (S L0 : List α) (N k : ℕ) : List α :=
  ((pairsN N S.length).take k).foldl (bStep mul inv inD S) L0

variable {S L0 : List α} {N : ℕ}

theorem foldK_succ {k : ℕ} (hk : k < N * S.length) :
    foldK (mul := mul) (inv := inv) (inD := inD) S L0 N (k + 1) =
      bStep mul inv inD S (foldK (mul := mul) (inv := inv) (inD := inD) S L0 N k)
        (k / S.length, k % S.length) := by
  have hk' : k < (pairsN N S.length).length := by rw [length_pairsN]; exact hk
  unfold foldK
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hk', getElem_pairsN hk']
  rfl

theorem foldK_prefix {k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ N * S.length) :
    foldK (mul := mul) (inv := inv) (inD := inD) S L0 N k <+:
      foldK (mul := mul) (inv := inv) (inD := inD) S L0 N k' := by
  induction k', hk using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' hkk ih =>
    rw [foldK_succ (by omega)]
    exact (ih (by omega)).trans (bStep_prefix _ _ _)

theorem foldK_stop {k : ℕ}
    (hlen : (foldK (mul := mul) (inv := inv) (inD := inD) S L0 N k).length ≤ k / S.length)
    {k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ N * S.length) :
    foldK (mul := mul) (inv := inv) (inD := inD) S L0 N k' =
      foldK (mul := mul) (inv := inv) (inD := inD) S L0 N k := by
  induction k', hk using Nat.le_induction with
  | base => rfl
  | succ k' hkk ih =>
    rw [foldK_succ (by omega), ih (by omega)]
    exact bStep_of_le (hlen.trans (Nat.div_le_div_right hkk))

theorem foldK_full :
    foldK (mul := mul) (inv := inv) (inD := inD) S L0 N (N * S.length) =
      (pairsN N S.length).foldl (bStep mul inv inD S) L0 := by
  unfold foldK
  rw [List.take_of_length_le (by rw [length_pairsN])]

/-- **The search is closed**: the image of every representative of index `< N` under every
generator has its right coset represented. -/
theorem exists_same_foldl {i r : ℕ} (hi : i < N) (hr : r < S.length)
    (hiL : i < ((pairsN N S.length).foldl (bStep mul inv inD S) L0).length) :
    ∃ t ∈ (pairsN N S.length).foldl (bStep mul inv inD S) L0,
      same mul inv inD (img mul S ((pairsN N S.length).foldl (bStep mul inv inD S) L0) (i, r))
        t = true ∨
      t = img mul S ((pairsN N S.length).foldl (bStep mul inv inD S) L0) (i, r) := by
  rw [← foldK_full] at hiL ⊢
  set R := S.length
  have hR : 0 < R := by omega
  have hk : i * R + r < N * R := by
    calc i * R + r < i * R + R := by omega
      _ = (i + 1) * R := by ring
      _ ≤ N * R := Nat.mul_le_mul_right _ hi
  have hdiv : (i * R + r) / R = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hr, zero_add]
  have hmod : (i * R + r) % R = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  by_cases hlt : i < (foldK (mul := mul) (inv := inv) (inD := inD) S L0 N (i * R + r)).length
  · obtain ⟨t, ht, hs⟩ := exists_same_bStep (mul := mul) (inv := inv) (inD := inD)
      (S := S) (L := foldK (mul := mul) (inv := inv) (inD := inD) S L0 N (i * R + r))
      (ir := (i, r)) hlt
    have e : foldK (mul := mul) (inv := inv) (inD := inD) S L0 N (i * R + r + 1) =
        bStep mul inv inD S (foldK (mul := mul) (inv := inv) (inD := inD) S L0 N (i * R + r))
          (i, r) := by
      rw [foldK_succ hk, hdiv, hmod]
    rw [← e] at ht
    have hpre := foldK_prefix (mul := mul) (inv := inv) (inD := inD) (S := S) (L0 := L0)
      (N := N) (Nat.le_succ (i * R + r)) hk
    have hpre' := foldK_prefix (mul := mul) (inv := inv) (inD := inD) (S := S) (L0 := L0)
      (N := N) (show i * R + r + 1 ≤ N * R by omega) le_rfl
    refine ⟨t, hpre'.subset ht, ?_⟩
    rw [← img_prefix (hpre.trans hpre') hlt]
    exact hs
  · exfalso
    rw [foldK_stop (by rw [hdiv]; omega) (Nat.le_of_lt hk) le_rfl] at hiL
    exact hlt hiL

theorem foldl_prefix' (ps : List (ℕ × ℕ)) (L : List α) :
    L <+: ps.foldl (bStep mul inv inD S) L := by
  induction ps generalizing L with
  | nil => exact List.prefix_refl L
  | cons ir ps ih => exact (bStep_prefix S L ir).trans (ih _)

/-- An invariant of the search. -/
theorem foldl_inv' (Inv : List α → Prop) (ps : List (ℕ × ℕ))
    (hstep : ∀ L, ∀ ir ∈ ps, Inv L → Inv (bStep mul inv inD S L ir)) (L : List α)
    (hL : Inv L) : Inv (ps.foldl (bStep mul inv inD S) L) := by
  induction ps generalizing L with
  | nil => exact hL
  | cons ir ps ih =>
    exact ih (fun L' ir' hir' => hstep L' ir' (List.mem_cons_of_mem _ hir')) _
      (hstep L ir List.mem_cons_self hL)

end Alg

/-! ### Correctness -/

section Correct

/-- In a finite group, the subgroup generated by a set is the submonoid it generates. -/
theorem mem_submonoid_closure_of_mem_closure {G : Type*} [Group G] [Finite G] {s : Set G} {x : G}
    (hx : x ∈ Subgroup.closure s) : x ∈ Submonoid.closure s := by
  let H : Subgroup G :=
    { Submonoid.closure s with
      inv_mem' := by
        intro y hy
        have hpow : y⁻¹ = y ^ (orderOf y - 1) := by
          rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos y),
            pow_orderOf_eq_one]
        rw [hpow]
        exact Submonoid.pow_mem _ hy _ }
  have hle : Subgroup.closure s ≤ H := (Subgroup.closure_le H).2 fun y hy =>
    Submonoid.subset_closure hy
  exact hle hx

variable {α : Type} [Inhabited α] {mul : α → α → α} {inv : α → α} {inD : α → Bool}
  {G : Type*} [Group G] {Rep : α → G → Prop} {D 𝒢 : Subgroup G}

/-- The compatibility of the representatives with the group. -/
structure RepOK (mul : α → α → α) (inv : α → α) (inD : α → Bool) (Rep : α → G → Prop)
    (D : Subgroup G) : Prop where
  mul : ∀ a b x y, Rep a x → Rep b y → Rep (mul a b) (x * y)
  inv : ∀ a x, Rep a x → Rep (inv a) x⁻¹
  memD : ∀ a x, Rep a x → (inD a = true ↔ x ∈ D)

/-- The invariant of the search: the representatives list elements of `a ⟨S⟩` in distinct right
cosets of `D`. -/
def OrbInv (Rep : α → G → Prop) (D : Subgroup G) (a' : G) (S' : List G) (L : List α) : Prop :=
  ∃ L' : List G, List.Forall₂ Rep L L' ∧ (∀ x ∈ L', a'⁻¹ * x ∈ Subgroup.closure {g | g ∈ S'}) ∧
    (L'.Pairwise fun x y => x * y⁻¹ ∉ D) ∧ L'.head? = some a'

theorem forall₂_getD {β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {i : ℕ} (hi : i < l.length) :
    R (l.getD i default) (l'[i]'(h.length_eq ▸ hi)) := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.forall₂_iff_get.1 h |>.2 i hi _

theorem not_mem_of_pairwise {L' : List G} (hP : L'.Pairwise fun x y => x * y⁻¹ ∉ D)
    {i j : ℕ} (hi : i < L'.length) (hj : j < L'.length) (hij : L'[i] * L'[j]⁻¹ ∈ D) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact List.pairwise_iff_getElem.1 hP i j hi hj h hij
  · refine List.pairwise_iff_getElem.1 hP j i hj hi h ?_
    have := D.inv_mem hij
    rwa [mul_inv_rev, inv_inv] at this

variable (hR : RepOK mul inv inD Rep D)
include hR

omit [Inhabited α] in
theorem same_iff {x t : α} {x' t' : G} (hx : Rep x x') (ht : Rep t t') :
    same mul inv inD x t = true ↔ x' * t'⁻¹ ∈ D :=
  hR.memD _ _ (hR.mul _ _ _ _ hx (hR.inv _ _ ht))

omit hR [Inhabited α] in
theorem orbInv_init {a : α} {a' : G} (ha : Rep a a') (S' : List G) :
    OrbInv Rep D a' S' [a] :=
  ⟨[a'], List.Forall₂.cons ha List.Forall₂.nil, by simp,
    List.pairwise_singleton _ _, rfl⟩

theorem orbInv_step {a' : G} {S : List α} {S' : List G} (hS : List.Forall₂ Rep S S')
    {L : List α} (hL : OrbInv Rep D a' S' L) {ir : ℕ × ℕ} (hr : ir.2 < S.length) :
    OrbInv Rep D a' S' (bStep mul inv inD S L ir) := by
  unfold bStep
  split_ifs with hi hany
  · exact hL
  · obtain ⟨L', hL', hmem, hP, hhd⟩ := hL
    have hlen := hL'.length_eq
    have hx : Rep (img mul S L ir) (L'[ir.1]'(hlen ▸ hi) * S'[ir.2]'(hS.length_eq ▸ hr)) :=
      hR.mul _ _ _ _ (forall₂_getD hL' hi) (forall₂_getD hS hr)
    refine ⟨L' ++ [L'[ir.1]'(hlen ▸ hi) * S'[ir.2]'(hS.length_eq ▸ hr)],
      List.rel_append hL' (List.Forall₂.cons hx List.Forall₂.nil), ?_, ?_, ?_⟩
    · intro x hx'
      rcases List.mem_append.1 hx' with hx' | hx'
      · exact hmem x hx'
      · rw [List.mem_singleton] at hx'
        subst hx'
        rw [← mul_assoc]
        exact Subgroup.mul_mem _ (hmem _ (List.getElem_mem _))
          (Subgroup.subset_closure (List.getElem_mem _))
    · rw [List.pairwise_append]
      refine ⟨hP, List.pairwise_singleton _ _, fun y hy z hz hyz => ?_⟩
      rw [List.mem_singleton] at hz
      subst hz
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      have hkL : k < L.length := hlen ▸ hk
      have hfalse : same mul inv inD (img mul S L ir) (L.getD k default) = true := by
        rw [same_iff hR hx (forall₂_getD hL' hkL)]
        have := D.inv_mem hyz
        rwa [mul_inv_rev, inv_inv] at this
      rw [List.getD_eq_getElem _ _ hkL] at hfalse
      exact hany (List.any_eq_true.2 ⟨_, List.getElem_mem hkL, hfalse⟩) |>.elim
    · rw [List.head?_append, hhd]
      rfl
  · exact hL

/-- The orbit satisfies the invariant. -/
theorem orbInv_orbit {a : α} {a' : G} (ha : Rep a a') {S : List α} {S' : List G}
    (hS : List.Forall₂ Rep S S') (N : ℕ) :
    OrbInv Rep D a' S' (orbit mul inv inD N a S) :=
  foldl_inv' (OrbInv Rep D a' S') _ (fun _ _ hir h => orbInv_step hR hS h (mem_pairsN hir).2)
    _ (orbInv_init ha S')

/-- **The orbit is complete**: if at most `N` right cosets of `D` meet `𝒢`, every image of a
representative under a generator has its right coset represented. -/
theorem orbit_closed {a : α} {a' : G} (ha : Rep a a') (ha𝒢 : a' ∈ 𝒢) {S : List α} {S' : List G}
    (hS : List.Forall₂ Rep S S') (hS𝒢 : ∀ g ∈ S', g ∈ 𝒢) {N : ℕ}
    (hcard : ∀ l : List G, (∀ x ∈ l, x ∈ 𝒢) → l.Pairwise (fun x y => x * y⁻¹ ∉ D) →
      l.length ≤ N) :
    (orbit mul inv inD N a S).length ≤ N ∧
      ∀ i < (orbit mul inv inD N a S).length, ∀ r < S.length,
        ∃ t ∈ orbit mul inv inD N a S,
          same mul inv inD (img mul S (orbit mul inv inD N a S) (i, r)) t = true := by
  obtain ⟨L', hL', hmem, hP, -⟩ := orbInv_orbit hR ha hS N
  have hcl : Subgroup.closure {g | g ∈ S'} ≤ 𝒢 := (Subgroup.closure_le _).2 hS𝒢
  have hlen : (orbit mul inv inD N a S).length ≤ N := by
    rw [hL'.length_eq]
    refine hcard L' (fun x hx => ?_) hP
    have := 𝒢.mul_mem ha𝒢 (hcl (hmem x hx))
    rwa [mul_inv_cancel_left] at this
  refine ⟨hlen, fun i hi r hr => ?_⟩
  obtain ⟨t, ht, hs⟩ := exists_same_foldl (mul := mul) (inv := inv) (inD := inD) (L0 := [a])
    (by omega) hr hi
  have hx : Rep (img mul S (orbit mul inv inD N a S) (i, r)) _ :=
    hR.mul _ _ _ _ (forall₂_getD hL' hi) (forall₂_getD hS hr)
  refine ⟨t, ht, hs.elim id fun he => ?_⟩
  rw [show t = img mul S (orbit mul inv inD N a S) (i, r) from he]
  refine (same_iff hR hx hx).2 ?_
  rw [mul_inv_cancel]
  exact D.one_mem

/-- **The answer of the filter**: `none` and `a ⟨S⟩` misses `D`, or an element `w ∈ a ⟨S⟩ ∩ D` and
generators of `⟨S⟩ ∩ D`. -/
def FiltSpec (Rep : α → G → Prop) (D : Subgroup G) (a' : G) (S' : List G) :
    Option (α × List α) → Prop
  | none => ∀ u ∈ Subgroup.closure {g | g ∈ S'}, a' * u ∉ D
  | some (w, gs) => ∃ w', Rep w w' ∧ w' ∈ D ∧ a'⁻¹ * w' ∈ Subgroup.closure {g | g ∈ S'} ∧
      ∃ gs' : List G, List.Forall₂ Rep gs gs' ∧
        Subgroup.closure {g | g ∈ gs'} = Subgroup.closure {g | g ∈ S'} ⊓ D

/-- **The filter is correct** (`family:derived-filter-construction`): if at most `N` right cosets of `D` meet the
ambient group `𝒢`, which contains `a` and the generators, `filt` computes `a ⟨S⟩ ∩ D`. -/
theorem filt_spec [Finite G] {a : α} {a' : G} (ha : Rep a a') (ha𝒢 : a' ∈ 𝒢) {S : List α}
    {S' : List G} (hS : List.Forall₂ Rep S S') (hS𝒢 : ∀ g ∈ S', g ∈ 𝒢) {N : ℕ}
    (hcard : ∀ l : List G, (∀ x ∈ l, x ∈ 𝒢) → l.Pairwise (fun x y => x * y⁻¹ ∉ D) →
      l.length ≤ N) :
    FiltSpec Rep D a' S' (filt mul inv inD N a S) := by
  set L := orbit mul inv inD N a S with hLdef
  obtain ⟨L', hL', hmem, hP, hhd⟩ := orbInv_orbit hR ha hS N
  rw [← hLdef] at hL'
  obtain ⟨-, hclo⟩ := orbit_closed hR ha ha𝒢 hS hS𝒢 hcard
  rw [← hLdef] at hclo
  have hlen : L.length = L'.length := hL'.length_eq
  set C := Subgroup.closure {g | g ∈ S'}
  -- the representative of the image of a representative under a generator
  have hrep : ∀ k < L.length, ∀ r < S.length,
      repIdx mul inv inD L (img mul S L (k, r)) < L.length ∧
        L'.getD k 1 * S'.getD r 1 *
          (L'.getD (repIdx mul inv inD L (img mul S L (k, r))) 1)⁻¹ ∈ D := by
    intro k hk r hr
    obtain ⟨t, ht, hs⟩ := hclo k hk r hr
    have hlt : repIdx mul inv inD L (img mul S L (k, r)) < L.length :=
      List.findIdx_lt_length.2 ⟨t, ht, hs⟩
    refine ⟨hlt, ?_⟩
    have hsame : same mul inv inD (img mul S L (k, r))
        (L.getD (repIdx mul inv inD L (img mul S L (k, r))) default) = true := by
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.findIdx_getElem (w := hlt)
    have hx : Rep (img mul S L (k, r)) (L'.getD k 1 * S'.getD r 1) := by
      rw [List.getD_eq_getElem _ _ (hlen ▸ hk), List.getD_eq_getElem _ _ (hS.length_eq ▸ hr)]
      exact hR.mul _ _ _ _ (forall₂_getD hL' hk) (forall₂_getD hS hr)
    have ht' := forall₂_getD hL' hlt
    rw [← List.getD_eq_getElem _ 1] at ht'
    exact (same_iff hR hx ht').1 hsame
  -- the right cosets of the representatives are permuted by the generators
  have hQ : ∀ u ∈ Submonoid.closure {g | g ∈ S'}, ∀ i < L.length, ∃ k < L.length,
      L'.getD i 1 * u * (L'.getD k 1)⁻¹ ∈ D := by
    intro u hu
    induction hu using Submonoid.closure_induction_right with
    | one => exact fun i hi => ⟨i, hi, by rw [mul_one, mul_inv_cancel]; exact D.one_mem⟩
    | mul_right u _ s hs ih =>
      intro i hi
      obtain ⟨k, hk, hD⟩ := ih i hi
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hs
      have hr' : r < S.length := hS.length_eq ▸ hr
      obtain ⟨hlt, hD'⟩ := hrep k hk r hr'
      refine ⟨_, hlt, ?_⟩
      rw [List.getD_eq_getElem _ 1 hr] at hD'
      have := D.mul_mem hD hD'
      simpa only [mul_assoc, inv_mul_cancel_left] using this
  have hmemG : ∀ k < L.length, a'⁻¹ * L'.getD k 1 ∈ C := fun k hk => by
    rw [List.getD_eq_getElem _ _ (hlen ▸ hk)]
    exact hmem _ (List.getElem_mem _)
  have hL0 : 0 < L.length := by
    rw [hlen]
    rcases L' with _ | ⟨x, xs⟩
    · simp at hhd
    · simp
  have ha0 : L'.getD 0 1 = a' := by
    rw [List.getD_eq_getElem _ _ (hlen ▸ hL0)]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (hlen ▸ hL0)] at hhd
    exact Option.some.inj hhd
  have hinD : ∀ k < L.length, (inD (L.getD k default) = true ↔ L'.getD k 1 ∈ D) := by
    intro k hk
    rw [List.getD_eq_getElem _ 1 (hlen ▸ hk)]
    exact hR.memD _ _ (forall₂_getD hL' hk)
  have hdist : ∀ i < L.length, ∀ j < L.length, L'.getD i 1 * (L'.getD j 1)⁻¹ ∈ D → i = j := by
    intro i hi j hj h
    rw [List.getD_eq_getElem _ _ (hlen ▸ hi), List.getD_eq_getElem _ _ (hlen ▸ hj)] at h
    exact not_mem_of_pairwise hP _ _ h
  unfold filt filtOf
  rw [← hLdef]
  split_ifs with hj
  · set j := L.findIdx inD
    set w' := L'.getD j 1
    have hw'D : w' ∈ D := (hinD j hj).1 (by
      rw [List.getD_eq_getElem _ _ hj]; exact List.findIdx_getElem (w := hj))
    -- the Schreier generators in the group
    let sg : ℕ × ℕ → G := fun ir => w'⁻¹ * (L'.getD ir.1 1 * S'.getD ir.2 1) *
      (L'.getD (repIdx mul inv inD L (img mul S L ir)) 1)⁻¹ * w'
    have hsgRep : ∀ ir ∈ pairsN L.length S.length,
        Rep (schreierG mul inv inD S L (L.getD j default) ir) (sg ir) := by
      rintro ⟨i, r⟩ hir
      obtain ⟨h1, h2⟩ := mem_pairsN hir
      obtain ⟨hlt, -⟩ := hrep i h1 r h2
      have hw := forall₂_getD hL' hj
      have hi := forall₂_getD hL' h1
      have hk := forall₂_getD hL' hlt
      have hs := forall₂_getD hS h2
      rw [← List.getD_eq_getElem _ 1] at hw hi hk hs
      exact hR.mul _ _ _ _ (hR.mul _ _ _ _ (hR.mul _ _ _ _ (hR.inv _ _ hw) (hR.mul _ _ _ _ hi hs))
        (hR.inv _ _ hk)) hw
    have hsgD : ∀ ir ∈ pairsN L.length S.length, sg ir ∈ C ⊓ D := by
      rintro ⟨i, r⟩ hir
      obtain ⟨h1, h2⟩ := mem_pairsN hir
      obtain ⟨hlt, hD⟩ := hrep i h1 r h2
      refine ⟨?_, ?_⟩
      · have e : sg (i, r) = (a'⁻¹ * w')⁻¹ * (a'⁻¹ * L'.getD i 1) * S'.getD r 1 *
            (a'⁻¹ * L'.getD (repIdx mul inv inD L (img mul S L (i, r))) 1)⁻¹ * (a'⁻¹ * w') := by
          simp only [sg, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
        rw [e]
        have hs : S'.getD r 1 ∈ C := by
          rw [List.getD_eq_getElem _ _ (hS.length_eq ▸ h2)]
          exact Subgroup.subset_closure (List.getElem_mem _)
        exact C.mul_mem (C.mul_mem (C.mul_mem (C.mul_mem (C.inv_mem (hmemG j hj))
          (hmemG _ h1)) hs) (C.inv_mem (hmemG _ hlt))) (hmemG j hj)
      · have := D.mul_mem (D.mul_mem (D.inv_mem hw'D) hD) hw'D
        exact (by simpa only [sg, mul_assoc] using this : sg (i, r) ∈ D)
    refine ⟨w', ?_, hw'D, hmemG j hj, (pairsN L.length S.length).map sg, ?_, ?_⟩
    · have := forall₂_getD hL' hj
      rwa [← List.getD_eq_getElem _ 1] at this
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact hsgRep
    · apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro _ hg
        obtain ⟨ir, hir, rfl⟩ := List.mem_map.1 hg
        exact hsgD ir hir
      · rintro u ⟨huC, huD⟩
        set T := Subgroup.closure {g | g ∈ (pairsN L.length S.length).map sg}
        have hT : ∀ ir ∈ pairsN L.length S.length, sg ir ∈ T := fun ir hir =>
          Subgroup.subset_closure (List.mem_map_of_mem hir)
        -- the Schreier argument
        have hP' : ∀ v ∈ Submonoid.closure {g | g ∈ S'}, ∀ i < L.length, ∃ k < L.length,
            L'.getD i 1 * v * (L'.getD k 1)⁻¹ ∈ D ∧
              w'⁻¹ * (L'.getD i 1 * v * (L'.getD k 1)⁻¹) * w' ∈ T := by
          intro v hv
          induction hv using Submonoid.closure_induction_right with
          | one => exact fun i hi => ⟨i, hi, by rw [mul_one, mul_inv_cancel]; exact D.one_mem,
              by rw [mul_one, mul_inv_cancel, mul_one, inv_mul_cancel]; exact T.one_mem⟩
          | mul_right v _ s hs ih =>
            intro i hi
            obtain ⟨k, hk, hD, hTk⟩ := ih i hi
            obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hs
            have hr' : r < S.length := hS.length_eq ▸ hr
            obtain ⟨hlt, hD'⟩ := hrep k hk r hr'
            have hsg := hT (k, r) (mem_pairsN_of hk hr')
            refine ⟨_, hlt, ?_, ?_⟩
            · rw [List.getD_eq_getElem _ 1 hr] at hD'
              have := D.mul_mem hD hD'
              simpa only [mul_assoc, inv_mul_cancel_left] using this
            · have := T.mul_mem hTk hsg
              simp only [sg] at this
              rw [List.getD_eq_getElem _ 1 hr] at this
              simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] using this
        obtain ⟨k, hk, hD, hTk⟩ := hP' u (mem_submonoid_closure_of_mem_closure huC) j hj
        have hkD : L'.getD k 1 ∈ D := by
          have := D.inv_mem (D.mul_mem (D.inv_mem (D.mul_mem hw'D huD)) hD)
          have e : L'.getD k 1 = ((w' * u)⁻¹ * (L'.getD j 1 * u * (L'.getD k 1)⁻¹))⁻¹ := by
            simp only [w']; group
          rw [e]; exact this
        have hkj : k = j := hdist k hk j hj (D.mul_mem hkD (D.inv_mem hw'D))
        subst hkj
        have e : u = w'⁻¹ * (L'.getD j 1 * u * (L'.getD j 1)⁻¹) * w' := by
          simp only [w']; group
        rw [e]; exact hTk
  · intro u hu hD
    obtain ⟨k, hk, hkD⟩ := hQ u (mem_submonoid_closure_of_mem_closure hu) 0 hL0
    rw [ha0] at hkD
    have hk' : L'.getD k 1 ∈ D := by
      have := D.inv_mem (D.mul_mem (D.inv_mem hD) hkD)
      have e : L'.getD k 1 = ((a' * u)⁻¹ * (a' * u * (L'.getD k 1)⁻¹))⁻¹ := by group
      rw [e]; exact this
    have hkm : L.getD k default ∈ L := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    exact hj (List.findIdx_lt_length.2 ⟨L.getD k default, hkm, (hinD k hk).2 hk'⟩)

end Correct

end GroupIso.W4Cl
