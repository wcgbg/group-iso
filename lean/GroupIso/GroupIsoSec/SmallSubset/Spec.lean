import GroupIso.GroupIsoSec.SmallSubset.Perm
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Nat.Log

/-!
# `group:small-subset`: correctness of the table

The entries of the table of `Defs.lean` are the setwise transporters of the subproblems, for a
group `G ≤ Sym(n)` given by generators (`step_spec`).

* `SetMaps h X Y`: `h` maps the points of `X` onto the points of `Y`. `setStab G X` is the set
  stabilizer.
* `combine_spec`: `transport:union` (`prelim:transporter-unions`) on listed cosets. If the cosets lie in
  the transporter, with generators in the set stabilizer, and cover it, then `combine` returns
  the transporter, with a succinct generating set of the stabilizer.
* `cand_spec`: the coset for one bit `j`, from the entry of `M - 2^j` and one point transporter
  (`group:small-subset`, with `A_2` a single point).
* `step_spec`: one entry of the table, from the earlier ones.

The black boxes enter through `TrSpec` and `SgSpec`, the specifications of `sims71_transporter`
and `sims71_succinctGens` on tuples.
-/

namespace GroupIso.GroupIsoSec.SmallSubsetAlg

open Equiv

variable {n : ℕ}

/-! ### Setwise mapping -/

/-- `h` maps the points of `X` onto the points of `Y`, as subsets of `Fin n`. -/
def SetMaps (h : Perm (Fin n)) (X Y : List ℕ) : Prop :=
  ∀ i : Fin n, (i : ℕ) ∈ X ↔ (h i : ℕ) ∈ Y

theorem SetMaps.one (X : List ℕ) : SetMaps (1 : Perm (Fin n)) X X := fun _ => Iff.rfl

theorem SetMaps.mul {g h : Perm (Fin n)} {X Y Z : List ℕ} (hg : SetMaps g Y Z)
    (hh : SetMaps h X Y) : SetMaps (g * h) X Z := fun i => (hh i).trans (hg (h i))

theorem perm_apply_inv (σ : Perm (Fin n)) (x : Fin n) : σ (σ⁻¹ x) = x := by simp

theorem SetMaps.inv {h : Perm (Fin n)} {X Y : List ℕ} (hh : SetMaps h X Y) :
    SetMaps h⁻¹ Y X := fun i => by
  have := hh (h⁻¹ i)
  rw [perm_apply_inv] at this
  exact this.symm

theorem SetMaps.of_mul {t h : Perm (Fin n)} {X Y : List ℕ} (ht : SetMaps t X Y)
    (hth : SetMaps (t * h) X Y) : SetMaps h X X := by
  have := ht.inv.mul hth
  rwa [← mul_assoc, inv_mul_cancel, one_mul] at this

/-- The set stabilizer of `X` in `G`. -/
def setStab (G : Subgroup (Perm (Fin n))) (X : List ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {h | h ∈ G ∧ SetMaps h X X}
  one_mem' := ⟨G.one_mem, SetMaps.one X⟩
  mul_mem' ha hb := ⟨G.mul_mem ha.1 hb.1, ha.2.mul hb.2⟩
  inv_mem' ha := ⟨G.inv_mem ha.1, ha.2.inv⟩

theorem mem_setStab {G : Subgroup (Perm (Fin n))} {X : List ℕ} {h : Perm (Fin n)} :
    h ∈ setStab G X ↔ h ∈ G ∧ SetMaps h X X := Iff.rfl

/-- Adding a point: if `X = X' ⊔ {a}`, `Y = Y' ⊔ {b}` and `g a = b`, then `g` maps `X` onto `Y`
exactly when it maps `X'` onto `Y'`. -/
theorem setMaps_extend {g : Perm (Fin n)} {X X' Y Y' : List ℕ} {a : Fin n}
    (hX : ∀ x : ℕ, x ∈ X ↔ x ∈ X' ∨ x = a) (haX : (a : ℕ) ∉ X')
    (hY : ∀ y : ℕ, y ∈ Y' ↔ y ∈ Y ∧ y ≠ g a) (hbY : (g a : ℕ) ∈ Y) :
    SetMaps g X Y ↔ SetMaps g X' Y' := by
  have hga : ∀ i : Fin n, (g i : ℕ) = g a ↔ (i : ℕ) = a := fun i => by
    rw [Fin.val_eq_val, Fin.val_eq_val, g.apply_eq_iff_eq]
  constructor
  · intro h i
    rw [hY, ← h i, hX]
    constructor
    · intro hi; exact ⟨Or.inl hi, fun e => haX ((hga i).1 e ▸ hi)⟩
    · rintro ⟨hi | hi, hne⟩
      · exact hi
      · exact absurd ((hga i).2 hi) hne
  · intro h i
    rw [hX, h i, hY]
    constructor
    · rintro (⟨hi, -⟩ | hi)
      · exact hi
      · have : g i = g a := Fin.ext ((hga i).2 hi)
        rw [this]; exact hbY
    · intro hi
      by_cases e : (g i : ℕ) = g a
      · exact Or.inr ((hga i).1 e)
      · exact Or.inl ⟨hi, e⟩

/-- A listed permutation of a list in `Forall₂ PermRep` relation lists one of the permutations. -/
theorem exists_mem_of_forall₂ {ls : List (List ℕ)} {hs : List (Perm (Fin n))}
    (h : List.Forall₂ (PermRep n) ls hs) {l : List ℕ} (hl : l ∈ ls) :
    ∃ s ∈ hs, PermRep n l s := by
  induction h with
  | nil => simp at hl
  | cons hab _ ih =>
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨s, hs, hls⟩ := ih hl
      exact ⟨s, List.mem_cons_of_mem _ hs, hls⟩

/-! ### The black boxes -/

/-- The specification of the point transporter `sims71_transporter`, on tuples. -/
def TrSpec (tr : TrAlg) : Prop :=
  ∀ (n : ℕ) (gs : List (List ℕ)) (u v : ℕ) (hu : u < n) (hv : v < n), PermsOK n gs →
    TransOutSpec (genGroup n gs) {g | g ⟨u, hu⟩ = ⟨v, hv⟩} (tr ((n, gs), u, v))

/-- The specification of the succinct generating set `sims71_succinctGens`, on tuples. -/
def SgSpec (sg : SgAlg) : Prop :=
  ∀ (n : ℕ) (gs : List (List ℕ)), PermsOK n gs →
    (∀ i ∈ sg (n, gs), i < gs.length) ∧
      (sg (n, gs)).length ≤ Nat.log 2 (Nat.card (genGroup n gs)) ∧
      Subgroup.closure {g | ∃ i ∈ sg (n, gs), decPerm n (gs.getD i []) = g} = genGroup n gs

/-- A succinct generating set of a subgroup of `Sym(n)` has at most `n²` elements. -/
theorem log_card_le (H : Subgroup (Perm (Fin n))) : Nat.log 2 (Nat.card H) ≤ n * n := by
  have h1 : Nat.card H ≤ Nat.card (Perm (Fin n)) := H.card_le_card_group
  rw [Nat.card_perm, Nat.card_fin] at h1
  have h2 : n ^ n ≤ 2 ^ (n * n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
  calc Nat.log 2 (Nat.card H) ≤ Nat.log 2 (2 ^ (n * n)) :=
        Nat.log_mono_right (h1.trans ((Nat.factorial_le_pow n).trans h2))
    _ = n * n := Nat.log_pow (by norm_num) _

/-! ### Combining cosets: `transport:union` -/

/-- A listed coset `t ⟨gs⟩` of elements of `G` mapping `X` onto `Y`, with generators in the set
stabilizer of `X`. -/
def CosetOK (G : Subgroup (Perm (Fin n))) (X Y : List ℕ) (c : Coset) : Prop :=
  IsPerm n c.1 ∧ decPerm n c.1 ∈ G ∧ SetMaps (decPerm n c.1) X Y ∧
    ∀ l ∈ c.2, IsPerm n l ∧ decPerm n l ∈ setStab G X

/-- The listed cosets cover the elements of `G` mapping `X` onto `Y`. -/
def Covers (G : Subgroup (Perm (Fin n))) (X Y : List ℕ) (cs : List Coset) : Prop :=
  ∀ g ∈ G, SetMaps g X Y → ∃ c ∈ cs,
    ∃ s ∈ Subgroup.closure {x | ∃ l ∈ c.2, decPerm n l = x}, g = decPerm n c.1 * s

/-- **`transport:union`** (`prelim:transporter-unions`) on listed cosets: the union of cosets that lie in
the transporter and cover it is the transporter, and `combine` returns it with a succinct
generating set of the stabilizer. -/
theorem combine_spec {sg : SgAlg} (hsg : SgSpec sg) {G : Subgroup (Perm (Fin n))}
    {X Y : List ℕ} {cs : List Coset} (hok : ∀ c ∈ cs, CosetOK G X Y c) (hcov : Covers G X Y cs) :
    TransOutSpec G {h | SetMaps h X Y} (combine sg n cs) := by
  cases cs with
  | nil =>
    intro h hG hT
    obtain ⟨c, hc, -⟩ := hcov h hG hT
    simp at hc
  | cons c0 rest =>
    have hc0 := hok c0 List.mem_cons_self
    set t0 := decPerm n c0.1 with ht0
    set U := unionGens n (c0 :: rest) with hUdef
    -- every listed generator lies in the set stabilizer
    have hU : ∀ l ∈ U, IsPerm n l ∧ decPerm n l ∈ setStab G X := by
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨c, hc, hlc⟩ := List.mem_flatMap.1 hl
        exact (hok c hc).2.2.2 l hlc
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
        have hcok := hok c hc
        have hrep := permRep_mulL (permRep_invL (permRep_decPerm hc0.1)) (permRep_decPerm hcok.1)
        refine ⟨⟨_, hrep⟩, ?_⟩
        rw [firstRep, List.headD_cons, decPerm_eq hrep]
        refine ⟨G.mul_mem (G.inv_mem hc0.2.1) hcok.2.1, SetMaps.of_mul hc0.2.2.1 ?_⟩
        rw [← mul_assoc, mul_inv_cancel, one_mul]
        exact hcok.2.2.1
    have hUok : PermsOK n U := fun l hl => hU l hl |>.1
    obtain ⟨hlt, hlen, hcl⟩ := hsg n U hUok
    set idx := sg (n, U)
    have htake : idx.take (n * n) = idx :=
      List.take_of_length_le (hlen.trans (log_card_le _))
    have hgens : (idx.take (n * n)).map (fun i => normL n (U.getD i [])) =
        idx.map fun i => U.getD i [] := by
      rw [htake]
      refine List.map_congr_left fun i hi => ?_
      have hmem : U.getD i [] ∈ U := by
        rw [List.getD_eq_getElem _ _ (hlt i hi)]; exact List.getElem_mem _
      exact normL_eq (permRep_decPerm (hU _ hmem).1)
    have hcomb : combine sg n (c0 :: rest) =
        some (c0.1, idx.map fun i => U.getD i []) := by
      simp only [combine, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [← hgens, firstRep, List.headD_cons,
        normL_eq (permRep_decPerm hc0.1)]
    rw [hcomb]
    have hL : ∀ l ∈ idx.map (fun i => U.getD i []), l ∈ U := by
      intro l hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      rw [List.getD_eq_getElem _ _ (hlt i hi)]; exact List.getElem_mem _
    have hLok : PermsOK n (idx.map fun i => U.getD i []) := fun l hl => hUok l (hL l hl)
    refine ⟨t0, permRep_decPerm hc0.1, hc0.2.1, hc0.2.2.1, _, forall₂_decPerm hLok,
      fun g hg => ?_, fun h => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact (hU l (hL l hl)).2.1
    · -- the closure of the listed generators is the stabilizer
      have hset : {g | g ∈ (idx.map fun i => U.getD i []).map (decPerm n)} =
          {g | ∃ i ∈ idx, decPerm n (U.getD i []) = g} := by
        ext g; simp
      have hcl' : Subgroup.closure {g | g ∈ (idx.map fun i => U.getD i []).map (decPerm n)} =
          Subgroup.closure {g | g ∈ U.map (decPerm n)} := by
        rw [hset, hcl, genGroup_eq_closure_decPerm hUok]
      rw [hcl']
      constructor
      · intro hh
        have hle : Subgroup.closure {g | g ∈ U.map (decPerm n)} ≤ setStab G X := by
          rw [Subgroup.closure_le]
          intro g hg
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
          exact (hU l hl).2
        obtain ⟨hG, hS⟩ := hle hh
        exact ⟨hG, hc0.2.2.1.mul hS⟩
      · rintro ⟨hG, hS⟩
        obtain ⟨c, hc, s, hs, hgs⟩ := hcov (t0 * h) (G.mul_mem hc0.2.1 hG) hS
        have hq : t0⁻¹ * decPerm n c.1 ∈ Subgroup.closure {g | g ∈ U.map (decPerm n)} := by
          apply Subgroup.subset_closure
          refine List.mem_map.2 ⟨mulL n (invL n c0.1) c.1, ?_, ?_⟩
          · exact List.mem_append_right _ (List.mem_map.2 ⟨c, hc, by rw [firstRep,
              List.headD_cons]⟩)
          · exact decPerm_eq (permRep_mulL (permRep_invL (permRep_decPerm hc0.1))
              (permRep_decPerm (hok c hc).1))
        have hs' : s ∈ Subgroup.closure {g | g ∈ U.map (decPerm n)} := by
          refine Subgroup.closure_mono ?_ hs
          rintro x ⟨l, hl, rfl⟩
          exact List.mem_map.2 ⟨l, List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, hl⟩), rfl⟩
        have : h = (t0⁻¹ * decPerm n c.1) * s := by
          rw [mul_assoc, ← hgs, ← mul_assoc, inv_mul_cancel, one_mul]
        rw [this]
        exact Subgroup.mul_mem _ hq hs'

/-! ### Subproblems -/

/-- Valid parameters `(n, A, B, gens)`: listed permutations, and duplicate-free lists of points
of the same length. -/
structure ParOK (par : Par) : Prop where
  perms : PermsOK par.1 par.2.2.2
  nodupA : par.2.1.Nodup
  nodupB : par.2.2.1.Nodup
  len : par.2.1.length = par.2.2.1.length
  ltA : ∀ x ∈ par.2.1, x < par.1
  ltB : ∀ x ∈ par.2.2.1, x < par.1

/-- The points of `B` at the bits of `M` below `k`. -/
def sel (B : List ℕ) (k M : ℕ) : List ℕ := (bitsBelow k M).map fun j => B.getD j 0

/-- Entry `M` of the table: the coset of the elements of `G` mapping the first `c` points of `A`
onto `sel B k M`, where `k = |A|` and `c` is the number of bits of `M` below `k`. -/
def EntryOK (par : Par) (M : ℕ) (e : TransOut) : Prop :=
  TransOutSpec (genGroup par.1 par.2.2.2)
    {h | SetMaps h (par.2.1.take (popc par.2.1.length M)) (sel par.2.2.1 par.2.1.length M)} e

theorem mem_sel {B : List ℕ} {k M y : ℕ} :
    y ∈ sel B k M ↔ ∃ j, j < k ∧ M.testBit j = true ∧ B.getD j 0 = y := by
  simp only [sel, List.mem_map, mem_bitsBelow, and_assoc]

theorem mem_sel_clr {B : List ℕ} {k M j y : ℕ} (hB : B.Nodup) (hk : k ≤ B.length) (hj : j < k)
    (h : M.testBit j = true) : y ∈ sel B k (clr M j) ↔ y ∈ sel B k M ∧ y ≠ B.getD j 0 := by
  simp only [mem_sel, testBit_clr h, Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨i, hi, ⟨hMi, hij⟩, rfl⟩
    refine ⟨⟨i, hi, hMi, rfl⟩, fun e => hij ?_⟩
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
    exact hB.getElem_inj.1 e
  · rintro ⟨⟨i, hi, hMi, rfl⟩, hne⟩
    exact ⟨i, hi, ⟨hMi, fun e => hne (e ▸ rfl)⟩, rfl⟩

/-- The first `c` points of `A` are the first `c - 1` points and `a_{c-1}`. -/
theorem mem_take_pred {A : List ℕ} {c x : ℕ} (hc : 0 < c) (hcA : c ≤ A.length) :
    x ∈ A.take c ↔ x ∈ A.take (c - 1) ∨ x = A.getD (c - 1) 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by omega), List.take_add_one,
    List.getElem?_eq_getElem (by omega), Option.toList_some, List.mem_append,
    List.mem_singleton]

theorem getD_pred_not_mem_take {A : List ℕ} {c : ℕ} (hA : A.Nodup) (hc : 0 < c)
    (hcA : c ≤ A.length) : A.getD (c - 1) 0 ∉ A.take (c - 1) := by
  rw [List.getD_eq_getElem _ _ (by omega)]
  intro hmem
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
  rw [List.getElem_take] at he
  have := hA.getElem_inj.1 he
  simp at hi
  omega

/-! ### One coset per bit -/

section Cand

variable {tr : TrAlg} {par : Par} {T : List TransOut}

/-- The coset for the bit `j` of `M = T.length` (`cand`): sound, and covering the elements
that map `a_{c-1}` to `b_j`, where `c` is the number of bits of `M` below `|A|`. -/
theorem cand_spec (htr : TrSpec tr) {A B : List ℕ} {gens0 : List (List ℕ)}
    (hpar : ParOK (n, A, B, gens0)) {j : ℕ} (hj : j < A.length)
    (hbit : T.length.testBit j = true)
    (hprev : EntryOK (n, A, B, gens0) (clr T.length j) (T.getD (clr T.length j) none)) :
    (∀ x ∈ cand tr n T (A.getD (popc A.length T.length - 1) 0) (B.getD j 0) j,
      CosetOK (genGroup n gens0) (A.take (popc A.length T.length))
        (sel B A.length T.length) x) ∧
      ∀ g ∈ genGroup n gens0,
        SetMaps g (A.take (popc A.length T.length)) (sel B A.length T.length) →
        ∀ ha : A.getD (popc A.length T.length - 1) 0 < n, (g ⟨_, ha⟩ : ℕ) = B.getD j 0 →
        ∃ x ∈ cand tr n T (A.getD (popc A.length T.length - 1) 0) (B.getD j 0) j,
          ∃ s ∈ Subgroup.closure {y | ∃ l ∈ x.2, decPerm n l = y}, g = decPerm n x.1 * s := by
  set k := A.length with hk
  set c := popc k T.length with hcdef
  set a := A.getD (c - 1) 0 with hadef
  set X := A.take c with hXdef
  set Y := sel B k T.length with hYdef
  set G := genGroup n gens0 with hG
  have hkB : k = B.length := hpar.len
  have hcpos : 0 < c := by
    have := popc_clr hj hbit; omega
  have hck : c ≤ k := popc_le k T.length
  have hpopc : popc k (clr T.length j) = c - 1 := by
    have := popc_clr hj hbit; omega
  have haA : a ∈ A := by
    rw [hadef, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have han : a < n := hpar.ltA a haA
  set b := B.getD j 0 with hb
  have hbB : b ∈ B := by rw [hb, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hbn : b < n := hpar.ltB b hbB
  set X' := A.take (c - 1) with hX'
  set Y' := sel B k (clr T.length j) with hY'
  have hXa : ∀ x : ℕ, x ∈ X ↔ x ∈ X' ∨ x = a := fun x => mem_take_pred hcpos (by omega)
  have haX' : a ∉ X' := getD_pred_not_mem_take hpar.nodupA hcpos (by omega)
  have hYb : ∀ y : ℕ, y ∈ Y' ↔ y ∈ Y ∧ y ≠ b := fun y =>
    mem_sel_clr hpar.nodupB (by omega) hj hbit
  have hbY : b ∈ Y := mem_sel.2 ⟨j, hj, hbit, rfl⟩
  -- the previous entry, for the first `c - 1` points
  have hprev' : TransOutSpec G {h | SetMaps h X' Y'} (T.getD (clr T.length j) none) := by
    have := hprev
    rwa [EntryOK, ← hk, hpopc] at this
  -- extension by `a ↦ b`
  have hext : ∀ g : Perm (Fin n), (g ⟨a, han⟩ : ℕ) = b → (SetMaps g X Y ↔ SetMaps g X' Y') :=
    fun g hg => setMaps_extend (a := ⟨a, han⟩) hXa haX' (fun y => hg ▸ hYb y) (hg ▸ hbY)
  simp only [cand]
  rcases hE : T.getD (clr T.length j) none with _ | ⟨t, gs⟩
  · -- no element maps the first `c - 1` points correctly
    rw [hE] at hprev'
    refine ⟨by simp, fun g hg hgXY ha hga => ?_⟩
    exact absurd ((hext g hga).1 hgXY) (hprev' g hg)
  · rw [hE] at hprev'
    obtain ⟨t', ht'rep, ht'G, ht'map, gs', hgs'rep, -, hK⟩ := hprev'
    have hKeq : genGroup n gs = Subgroup.closure {g | g ∈ gs'} :=
      genGroup_eq_closure_of_forall₂ hgs'rep
    have hK' : ∀ h, h ∈ genGroup n gs ↔ h ∈ G ∧ SetMaps (t' * h) X' Y' := by
      intro h; rw [hKeq]; exact hK h
    have hv : preL n t b = (t'⁻¹ ⟨b, hbn⟩ : Fin n) := preL_eq ht'rep ⟨b, hbn⟩
    have hvn : preL n t b < n := by rw [hv]; exact Fin.isLt _
    have htrs := htr n gs a (preL n t b) han hvn (permsOK_of_forall₂ hgs'rep)
    have hvF : (⟨preL n t b, hvn⟩ : Fin n) = t'⁻¹ ⟨b, hbn⟩ := Fin.ext hv
    rw [hvF] at htrs
    simp only [Option.elim]
    rcases hR : tr ((n, gs), a, preL n t b) with _ | ⟨w, hs⟩
    · -- no element of the stabilizer moves `a` to `t⁻¹ b`
      rw [hR] at htrs
      refine ⟨by simp, fun g hg hgXY ha hga => ?_⟩
      have hkK : t'⁻¹ * g ∈ genGroup n gs := by
        rw [hK']
        refine ⟨G.mul_mem (G.inv_mem ht'G) hg, ?_⟩
        rw [← mul_assoc, mul_inv_cancel, one_mul]
        exact (hext g hga).1 hgXY
      refine absurd ?_ (htrs _ hkK)
      show (t'⁻¹ * g) ⟨a, han⟩ = t'⁻¹ ⟨b, hbn⟩
      rw [Perm.mul_apply, show g ⟨a, han⟩ = ⟨b, hbn⟩ from Fin.ext hga]
    · rw [hR] at htrs
      obtain ⟨w', hw'rep, hw'K, hw'a, hs', hs'rep, hs'K, hcl⟩ := htrs
      have hw'a' : w' ⟨a, han⟩ = t'⁻¹ ⟨b, hbn⟩ := hw'a
      have hxrep : PermRep n (mulL n t w) (t' * w') := permRep_mulL ht'rep hw'rep
      have hclx : Subgroup.closure {y | ∃ l ∈ hs, decPerm n l = y} =
          Subgroup.closure {g | g ∈ hs'} := by
        congr 1
        ext y
        rw [← map_decPerm_of_forall₂ hs'rep]
        simp
      have hmapsa : (t' * w') ⟨a, han⟩ = ⟨b, hbn⟩ := by
        rw [Perm.mul_apply, hw'a', perm_apply_inv]
      refine ⟨fun x hx => ?_, fun g hg hgXY ha hga => ?_⟩
      · rw [List.mem_singleton] at hx
        subst hx
        obtain ⟨hw'G, hw'map⟩ := (hK' w').1 hw'K
        refine ⟨⟨_, hxrep⟩, ?_, ?_, fun l hl => ?_⟩
        · rw [decPerm_eq hxrep]; exact G.mul_mem ht'G hw'G
        · rw [decPerm_eq hxrep]
          exact (hext _ (by rw [hmapsa])).2 hw'map
        · obtain ⟨s, hs, hls⟩ := exists_mem_of_forall₂ hs'rep hl
          refine ⟨⟨s, hls⟩, ?_⟩
          rw [decPerm_eq hls]
          have hsK := hs'K s hs
          obtain ⟨hsG, hsmap⟩ := (hK' s).1 hsK
          have hsa : s ⟨a, han⟩ = ⟨a, han⟩ := by
            have := ((hcl s).1 (Subgroup.subset_closure hs)).2
            simp only [Set.mem_ofPred_eq, Perm.mul_apply] at this
            rw [← hw'a'] at this
            exact w'.injective this
          refine ⟨hsG, (setMaps_extend (a := ⟨a, han⟩) hXa haX' (fun y => ?_) ?_).2
            (SetMaps.of_mul ht'map hsmap)⟩
          · rw [hsa]
            constructor
            · intro hy; exact ⟨(hXa y).2 (Or.inl hy), fun e => haX' ((show y = a from e) ▸ hy)⟩
            · rintro ⟨hy, hne⟩
              rcases (hXa y).1 hy with hy | hy
              · exact hy
              · exact absurd hy hne
          · rw [hsa]; exact (hXa a).2 (Or.inr rfl)
      · have hgb : g ⟨a, han⟩ = ⟨b, hbn⟩ := Fin.ext hga
        have hkK : t'⁻¹ * g ∈ genGroup n gs := by
          rw [hK']
          refine ⟨G.mul_mem (G.inv_mem ht'G) hg, ?_⟩
          rw [← mul_assoc, mul_inv_cancel, one_mul]
          exact (hext g hga).1 hgXY
        have hsc : w'⁻¹ * (t'⁻¹ * g) ∈ Subgroup.closure {g | g ∈ hs'} := by
          rw [hcl]
          refine ⟨(genGroup n gs).mul_mem ((genGroup n gs).inv_mem hw'K) hkK, ?_⟩
          show (w' * (w'⁻¹ * (t'⁻¹ * g))) ⟨a, han⟩ = t'⁻¹ ⟨b, hbn⟩
          rw [← mul_assoc, mul_inv_cancel, one_mul, Perm.mul_apply, hgb]
        refine ⟨(mulL n t w, hs), List.mem_singleton_self _, _, by rw [hclx]; exact hsc, ?_⟩
        rw [decPerm_eq hxrep]
        group

end Cand

/-! ### One entry -/

/-- **One entry of the table** (`group:small-subset`): entry `M = T.length` is the transporter of
its subproblem when the earlier entries are. For `M` with no bit below `k`, it is `G` itself;
otherwise the cosets of the bits of `M` are combined by `transport:union`. -/
theorem step_spec {tr : TrAlg} {sg : SgAlg} (htr : TrSpec tr) (hsg : SgSpec sg) {par : Par}
    (hpar : ParOK par) (T : List TransOut)
    (hT : ∀ (i : ℕ) (hi : i < T.length), EntryOK par i T[i]) :
    EntryOK par T.length (step tr sg par T) := by
  obtain ⟨n, A, B, gens0⟩ := par
  have hprev : ∀ j, T.length.testBit j = true →
      EntryOK (n, A, B, gens0) (clr T.length j) (T.getD (clr T.length j) none) := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (clr_lt hj)]
    exact hT _ (clr_lt hj)
  unfold step
  simp only
  split
  · next hc =>
    set k := A.length
    set c := popc k T.length
    set a := A.getD (c - 1) 0
    have hkB : k = B.length := hpar.len
    have haA : a ∈ A := by
      simp only [a]; rw [List.getD_eq_getElem _ _ (by have := popc_le k T.length; omega)]
      exact List.getElem_mem _
    have han : a < n := hpar.ltA a haA
    refine combine_spec hsg (fun x hx => ?_) (fun g hg hgXY => ?_)
    · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨hjk, hbit⟩ := mem_bitsBelow.1 hj
      exact (cand_spec htr hpar hjk hbit (hprev j hbit)).1 x hx
    · -- `g a` is some `b_j`
      have haX : a ∈ A.take c := (mem_take_pred (x := a) hc (popc_le k T.length)).2 (Or.inr rfl)
      have hgaY := (hgXY ⟨a, han⟩).1 haX
      obtain ⟨j, hjk, hbit, hbj⟩ := mem_sel.1 hgaY
      obtain ⟨x, hx, hcov⟩ := (cand_spec htr hpar hjk hbit (hprev j hbit)).2 g hg hgXY han
        hbj.symm
      exact ⟨x, List.mem_flatMap.2 ⟨j, mem_bitsBelow.2 ⟨hjk, hbit⟩, hx⟩, hcov⟩
  · next hc =>
    -- no bit below `k`: the subproblem is trivial, and the answer is `G`
    have hc0 : popc A.length T.length = 0 := by omega
    have hsel : sel B A.length T.length = [] := by
      rw [sel, List.map_eq_nil_iff]
      exact List.eq_nil_of_length_eq_zero hc0
    refine ⟨1, permRep_range, Subgroup.one_mem _, ?_, gens0.map (decPerm n),
      forall₂_decPerm hpar.perms, fun g hg => ?_, fun h => ?_⟩
    · show SetMaps 1 _ _
      rw [hc0, hsel]; exact fun _ => by simp
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact mem_genGroup_of_permRep hl (permRep_decPerm (hpar.perms l hl))
    · rw [← genGroup_eq_closure_decPerm hpar.perms]
      simp only [Set.mem_ofPred_eq, one_mul, hc0, hsel, List.take_zero]
      exact ⟨fun hh => ⟨hh, fun _ => by simp⟩, fun hh => hh.1⟩

end GroupIso.GroupIsoSec.SmallSubsetAlg
