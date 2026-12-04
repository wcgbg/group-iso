import GroupIso.Prelim.QTMT
import GroupIso.Repr.PermSLP

/-!
# Permutations as image lists, and combining coset answers (`transport:union`)

`prelim:transporter-unions` (`transport:union`). This file is a copy, in the namespace
`GroupIso.ThreeTensor.Alg`, of the generic part of `GroupIso/GroupIsoSec/CohomTransport/Union.lean`
(`permMul`, `permInv`, `combine`, `transOutSpec_combine`). The copy is needed because that file
imports `GroupIso.ThreeTensor.Deg3` (through `CohomTransport/H1Trivial`), so `Deg3.lean` cannot
import it. The two copies can be merged by moving the generic part to `Repr/`.

The transporter `T = Trans_Γ(x, y)` of a group action is split along the left cosets `t K` of a
subgroup `K ≤ Γ`: each coset answer describes `{k ∈ K : t k ∈ T}`. The nonempty answers
`t w ⟨gs⟩` combine (`combine`) into the complete answer: the first `a = t₀ w₀` as the witness,
and as generators of the source stabilizer all `gs` and the quotients `a⁻¹ t w`
(`transOutSpec_combine`, the list form of `GroupIso.stabilizer_eq_closure_of_trans_eq_iUnion`).
The only property of `T` used is that it is closed under `(a, b, c) ↦ a b⁻¹ c` (`CosetClosed`).

`mulOut m a out` multiplies the witness of a transporter answer by `a` on the left
(`transOutSpec_mulOut`).
-/

namespace GroupIso.ThreeTensor.Alg

open Turing.MultiTapeTM

/-! ### Permutations as image lists -/

/-- The product `σ τ` (first `τ`) of listed permutations of `Fin m`. -/
def permMul (m : ℕ) (σ τ : List ℕ) : List ℕ := (List.range m).map fun i => σ.getD (τ.getD i 0) 0

/-- The inverse of a listed permutation of `Fin m`. -/
def permInv (m : ℕ) (σ : List ℕ) : List ℕ :=
  (List.range m).map fun i => ((List.range m).filter fun j => σ.getD j 0 == i).headD 0

variable {m : ℕ}

theorem permRep_permMul {σl τl : List ℕ} {σ τ : Equiv.Perm (Fin m)} (hσ : PermRep m σl σ)
    (hτ : PermRep m τl τ) : PermRep m (permMul m σl τl) (σ * τ) := by
  refine ⟨by simp [permMul], fun i => ?_⟩
  rw [permMul, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    hτ.2 i, hσ.2 (τ i)]
  rfl

theorem permRep_permInv {σl : List ℕ} {σ : Equiv.Perm (Fin m)} (hσ : PermRep m σl σ) :
    PermRep m (permInv m σl) σ⁻¹ := by
  refine ⟨by simp [permInv], fun i => ?_⟩
  rw [permInv, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  have hmem : ((σ⁻¹ i : Fin m) : ℕ) ∈ (List.range m).filter fun j => σl.getD j 0 == i := by
    simp only [List.mem_filter, List.mem_range, beq_iff_eq]
    refine ⟨(σ⁻¹ i).2, ?_⟩
    rw [hσ.2 (σ⁻¹ i)]
    simp
  obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  rw [hx, List.headD_cons]
  have hxm : x ∈ (List.range m).filter fun j => σl.getD j 0 == i := by rw [hx]; exact List.mem_cons_self ..
  simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hxm
  have e : ((σ ⟨x, hxm.1⟩ : Fin m) : ℕ) = i := (hσ.2 ⟨x, hxm.1⟩).symm.trans hxm.2
  have : σ ⟨x, hxm.1⟩ = i := Fin.ext e
  rw [← this]
  simp

theorem forall₂_decPerm {ls : List (List ℕ)} (h : ∀ l ∈ ls, ∃ σ, PermRep m l σ) :
    List.Forall₂ (PermRep m) ls (ls.map (decPerm m)) := by
  induction ls with
  | nil => exact List.Forall₂.nil
  | cons l ls ih =>
    obtain ⟨σ, hσ⟩ := h l (List.mem_cons_self ..)
    exact List.Forall₂.cons (by rw [decPerm_eq hσ]; exact hσ)
      (ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))

/-! ### The combination -/

/-- The nonempty coset answers, as pieces `(t w, gs)`. -/
def pieces (m : ℕ) (L : List (List ℕ × TransOut)) : List (List ℕ × List (List ℕ)) :=
  (L.filter fun x => x.2.isSome).map fun x =>
    (permMul m x.1 (x.2.getD ([], [])).1, (x.2.getD ([], [])).2)

/-- The witness of the first piece. -/
def firstPiece (P : List (List ℕ × List (List ℕ))) : List ℕ := (P.map (·.1)).getD 0 []

/-- The generators of the combined answer with witness `a`: the generators `gs` of the pieces
and the quotients `a⁻¹ b` of the pieces `b`. -/
def combineGens (m : ℕ) (P : List (List ℕ × List (List ℕ))) (a : List ℕ) : List (List ℕ) :=
  (P.map (·.2)).flatten ++ P.map fun x => permMul m (permInv m a) x.1

/-- The combined answer: the first piece as witness, with `combineGens`. -/
def combine (m : ℕ) (L : List (List ℕ × TransOut)) : TransOut :=
  if 0 < (pieces m L).length then
    some (firstPiece (pieces m L), combineGens m (pieces m L) (firstPiece (pieces m L)))
  else none

theorem permMul_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List ℕ => permMul x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
  unfold permMul; polytime

theorem permInv_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => permInv x.1 x.2)
    (encPair encUnary (encList encUnary)) (encList encUnary) := by
  unfold permInv; polytime

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem permMul_polyTime' {m : γ → ℕ} {σ τ : γ → List ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hσ : ComputableInPolyTime σ enc (encList encUnary))
    (hτ : ComputableInPolyTime τ enc (encList encUnary)) :
    ComputableInPolyTime (fun x => permMul (m x) (σ x) (τ x)) enc (encList encUnary) :=
  permMul_polyTime.comp (g := fun x => (m x, σ x, τ x)) (hm.prod (hσ.prod hτ))

@[fun_prop]
theorem permInv_polyTime' {m : γ → ℕ} {σ : γ → List ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hσ : ComputableInPolyTime σ enc (encList encUnary)) :
    ComputableInPolyTime (fun x => permInv (m x) (σ x)) enc (encList encUnary) :=
  permInv_polyTime.comp (g := fun x => (m x, σ x)) (hm.prod hσ)

end PolyTime

/-- The encoding of lists of coset answers. -/
abbrev encCosetAnswers : List (List ℕ × TransOut) ↪ List Bool :=
  encList (encPair (encList encUnary) QTMTInst.encOut)

theorem pieces_polyTime : ComputableInPolyTime (fun x : ℕ × List (List ℕ × TransOut) =>
    pieces x.1 x.2) (encPair encUnary encCosetAnswers)
    (encList (encPair (encList encUnary) (encList (encList encUnary)))) := by
  unfold pieces; polytime

theorem combineGens_polyTime : ComputableInPolyTime
    (fun x : ℕ × List (List ℕ × List (List ℕ)) × List ℕ => combineGens x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList (encPair (encList encUnary) (encList (encList encUnary))))
      (encList encUnary))) (encList (encList encUnary)) := by
  unfold combineGens; polytime

theorem firstPiece_polyTime : ComputableInPolyTime firstPiece
    (encList (encPair (encList encUnary) (encList (encList encUnary)))) (encList encUnary) := by
  have h1 : ComputableInPolyTime (fun P : List (List ℕ × List (List ℕ)) => P.map (·.1))
      (encList (encPair (encList encUnary) (encList (encList encUnary))))
      (encList (encList encUnary)) := by polytime
  have h2 : ComputableInPolyTime (fun L : List (List ℕ) => L.getD 0 [])
      (encList (encList encUnary)) (encList encUnary) :=
    ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) []
  exact h2.comp h1

theorem combine_polyTime : ComputableInPolyTime (fun x : ℕ × List (List ℕ × TransOut) =>
    combine x.1 x.2) (encPair encUnary encCosetAnswers) QTMTInst.encOut := by
  have := pieces_polyTime
  have := combineGens_polyTime
  have := firstPiece_polyTime
  unfold combine; polytime

end GroupIso.ThreeTensor.Alg

namespace GroupIso.ThreeTensor.Alg

variable {m : ℕ}

/-! ### Correctness of the combination -/

/-- `T ⊆ Γ` is closed under `(a, b, c) ↦ a b⁻¹ c`: it is empty or a left coset of a subgroup,
as every transporter of a group action. -/
def CosetClosed (Γ : Subgroup (Equiv.Perm (Fin m))) (T : Set (Equiv.Perm (Fin m))) : Prop :=
  T ⊆ Γ ∧ ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a * b⁻¹ * c ∈ T

/-- The subgroup `{h ∈ Γ : a h ∈ T}`, for `a ∈ T`: the source stabilizer. -/
def stabOf {Γ : Subgroup (Equiv.Perm (Fin m))} {T : Set (Equiv.Perm (Fin m))}
    (hT : CosetClosed Γ T) {a : Equiv.Perm (Fin m)} (ha : a ∈ T) : Subgroup (Equiv.Perm (Fin m)) where
  carrier := {h | h ∈ Γ ∧ a * h ∈ T}
  one_mem' := ⟨Γ.one_mem, by simpa using ha⟩
  mul_mem' {x y} hx hy := ⟨Γ.mul_mem hx.1 hy.1, by
    have e : a * x * a⁻¹ * (a * y) = a * (x * y) := by group
    rw [← e]; exact hT.2 _ hx.2 _ ha _ hy.2⟩
  inv_mem' {x} hx := ⟨Γ.inv_mem hx.1, by
    have e : a * (a * x)⁻¹ * a = a * x⁻¹ := by group
    rw [← e]; exact hT.2 _ ha _ hx.2 _ ha⟩

theorem exists_mem_of_forall₂ {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, hR⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩

theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hR⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, hR⟩

/-- The data of a piece `(b, gs)`: `b ∈ T` and `⟨gs⟩ = {h ∈ K : b h ∈ T}`. -/
def PieceOK (K : Subgroup (Equiv.Perm (Fin m))) (T : Set (Equiv.Perm (Fin m)))
    (y : List ℕ × List (List ℕ)) (b : Equiv.Perm (Fin m)) (gs' : List (Equiv.Perm (Fin m))) :
    Prop :=
  PermRep m y.1 b ∧ b ∈ T ∧ List.Forall₂ (PermRep m) y.2 gs' ∧ (∀ g ∈ gs', g ∈ K) ∧
    ∀ h, h ∈ Subgroup.closure {g | g ∈ gs'} ↔ h ∈ K ∧ b * h ∈ T

/-- **`transport:union` for coset answers** (`prelim:transporter-unions`, `group:restriction-sylow-subgroup`). If `T ⊆ Γ` is a
transporter (`CosetClosed`), the listed representatives `t` cover `Γ` modulo `K ≤ Γ`, and each
answer describes `{k ∈ K : t k ∈ T}`, then `combine` describes `T`. -/
theorem transOutSpec_combine {Γ K : Subgroup (Equiv.Perm (Fin m))} {T : Set (Equiv.Perm (Fin m))}
    (hT : CosetClosed Γ T) (hK : K ≤ Γ) (L : List (List ℕ × TransOut))
    (hL : ∀ x ∈ L, ∃ t, PermRep m x.1 t ∧ t ∈ Γ ∧ TransOutSpec K {k | t * k ∈ T} x.2)
    (hcov : ∀ g ∈ Γ, ∃ x ∈ L, ∃ t, PermRep m x.1 t ∧ t⁻¹ * g ∈ K) :
    TransOutSpec Γ T (combine m L) := by
  -- the pieces
  have hP : ∀ y ∈ pieces m L, ∃ b gs', PieceOK K T y b gs' := by
    intro y hy
    simp only [pieces, List.mem_map, List.mem_filter] at hy
    obtain ⟨x, ⟨hx, hsome⟩, rfl⟩ := hy
    obtain ⟨t, ht, -, hspec⟩ := hL x hx
    obtain ⟨⟨w, gs⟩, hxo⟩ := Option.isSome_iff_exists.1 hsome
    rw [hxo] at hspec
    obtain ⟨w', hw, -, hwT, gs', hgs, hgsK, hcl⟩ := hspec
    refine ⟨t * w', gs', ?_, hwT, ?_, hgsK, fun h => ?_⟩
    · simp only [hxo, Option.getD_some]; exact permRep_permMul ht hw
    · simp only [hxo, Option.getD_some]; exact hgs
    · rw [hcl]; simp [mul_assoc]
  -- every element of `T` is reached by a piece
  have hreach : ∀ g ∈ T, ∃ y ∈ pieces m L, ∃ b gs', PieceOK K T y b gs' ∧
      b⁻¹ * g ∈ Subgroup.closure {g | g ∈ gs'} := by
    intro g hg
    obtain ⟨x, hx, t, ht, htg⟩ := hcov g (hT.1 hg)
    obtain ⟨t', ht', -, hspec⟩ := hL x hx
    rw [ht'.unique ht] at hspec
    rcases hxo : x.2 with _ | ⟨w, gs⟩
    · rw [hxo] at hspec
      exact absurd (by simpa using hg) (hspec _ htg)
    · rw [hxo] at hspec
      obtain ⟨w', hw, hwK, hwT, gs', hgs, hgsK, hcl⟩ := hspec
      have hy : (permMul m x.1 w, gs) ∈ pieces m L := by
        simp only [pieces, List.mem_map, List.mem_filter]
        exact ⟨x, ⟨hx, by simp [hxo]⟩, by simp [hxo]⟩
      refine ⟨_, hy, t * w', gs', ⟨permRep_permMul ht hw, hwT, hgs, hgsK, fun h => ?_⟩, ?_⟩
      · rw [hcl]; simp [mul_assoc]
      · rw [hcl]
        have e1 : (t * w')⁻¹ * g = w'⁻¹ * (t⁻¹ * g) := by group
        have e2 : t * (w' * ((t * w')⁻¹ * g)) = g := by group
        refine ⟨by rw [e1]; exact K.mul_mem (K.inv_mem hwK) htg, ?_⟩
        show t * (w' * ((t * w')⁻¹ * g)) ∈ T
        rw [e2]; exact hg
  unfold combine
  split_ifs with hpos
  · -- the first piece
    obtain ⟨y0, rest, hP0⟩ := List.exists_cons_of_length_pos hpos
    have hy0 : y0 ∈ pieces m L := by rw [hP0]; exact List.mem_cons_self ..
    obtain ⟨b0, gs0, hb0, hb0T, -, -, -⟩ := hP y0 hy0
    have hfirst : firstPiece (pieces m L) = y0.1 := by simp [firstPiece, hP0]
    rw [hfirst]
    set G := combineGens m (pieces m L) y0.1
    have hrep : ∀ l ∈ G, ∃ σ, PermRep m l σ := by
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨l', hl', hly⟩ := List.mem_flatten.1 hl
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl'
        obtain ⟨b, gs', -, -, hgs, -, -⟩ := hP y hy
        obtain ⟨g, -, hg⟩ := forall₂_exists_left hgs hly
        exact ⟨g, hg⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
        obtain ⟨b, gs', hb, -⟩ := hP y hy
        exact ⟨_, permRep_permMul (permRep_permInv hb0) hb⟩
    -- the generators
    have hchar : ∀ g ∈ G.map (decPerm m), (∃ y ∈ pieces m L, ∃ b gs', PieceOK K T y b gs' ∧ g ∈ gs') ∨
        ∃ y ∈ pieces m L, ∃ b gs', PieceOK K T y b gs' ∧ g = b0⁻¹ * b := by
      intro g hg
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨l', hl', hly⟩ := List.mem_flatten.1 hl
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl'
        obtain ⟨b, gs', hok⟩ := hP y hy
        obtain ⟨g, hg, hR⟩ := forall₂_exists_left hok.2.2.1 hly
        exact Or.inl ⟨y, hy, b, gs', hok, by rw [decPerm_eq hR]; exact hg⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
        obtain ⟨b, gs', hok⟩ := hP y hy
        exact Or.inr ⟨y, hy, b, gs', hok,
          decPerm_eq (permRep_permMul (permRep_permInv hb0) hok.1)⟩
    refine ⟨b0, hb0, hT.1 hb0T, hb0T, G.map (decPerm m), forall₂_decPerm hrep, fun g hg => ?_,
      fun h => ?_⟩
    · rcases hchar g hg with ⟨y, -, b, gs', hok, hgy⟩ | ⟨y, -, b, gs', hok, rfl⟩
      · exact hK (hok.2.2.2.1 g hgy)
      · exact Γ.mul_mem (Γ.inv_mem (hT.1 hb0T)) (hT.1 hok.2.1)
    · have hU : Subgroup.closure {g | g ∈ G.map (decPerm m)} = stabOf hT hb0T := by
        apply le_antisymm
        · rw [Subgroup.closure_le]
          intro g hg
          rcases hchar g hg with ⟨y, -, b, gs', hok, hgy⟩ | ⟨y, -, b, gs', hok, rfl⟩
          · have hgK := hok.2.2.2.1 g hgy
            have hbg := ((hok.2.2.2.2 g).1 (Subgroup.subset_closure hgy)).2
            refine ⟨hK hgK, ?_⟩
            have e : b0 * b⁻¹ * (b * g) = b0 * g := by group
            rw [← e]; exact hT.2 _ hb0T _ hok.2.1 _ hbg
          · refine ⟨Γ.mul_mem (Γ.inv_mem (hT.1 hb0T)) (hT.1 hok.2.1), ?_⟩
            simpa using hok.2.1
        · intro h hh
          obtain ⟨y, hy, b, gs', hok, hcl⟩ := hreach _ hh.2
          have e : h = (b0⁻¹ * b) * (b⁻¹ * (b0 * h)) := by group
          rw [e]
          refine Subgroup.mul_mem _ (Subgroup.subset_closure ?_) ?_
          · exact List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨y, hy, rfl⟩),
              decPerm_eq (permRep_permMul (permRep_permInv hb0) hok.1)⟩
          · refine (Subgroup.closure_mono ?_) hcl
            intro g hg
            obtain ⟨l, hl, hR⟩ := exists_mem_of_forall₂ hok.2.2.1 hg
            exact List.mem_map.2 ⟨l, List.mem_append_left _
              (List.mem_flatten.2 ⟨y.2, List.mem_map_of_mem hy, hl⟩), decPerm_eq hR⟩
      rw [hU]
      rfl
  · intro h _ hh
    obtain ⟨y, hy, -⟩ := hreach h hh
    exact hpos (List.length_pos_of_mem hy)

end GroupIso.ThreeTensor.Alg

namespace GroupIso.ThreeTensor.Alg

open Turing.MultiTapeTM

/-- Multiply the witness of a transporter answer by `a` on the left: `a (w ⟨gs⟩) = (a w) ⟨gs⟩`. -/
def mulOut (m : ℕ) (a : List ℕ) (out : TransOut) : TransOut :=
  out.map fun x => (permMul m a x.1, x.2)

theorem mulOut_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ × TransOut => mulOut x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) QTMTInst.encOut)) QTMTInst.encOut := by
  unfold mulOut; polytime

end GroupIso.ThreeTensor.Alg
