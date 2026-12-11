import GroupIso.Classical.Alg.Cogen.W12.SepBlock

/-!
# The single-factor components are separated from the rest of the shape

A helper for `W11Cogen.twoEnvCover_alg_same` (`family:binary-images`, `family:representation-reduction`), namespace
`GroupIso.W13Cogen`. A component is *single-factor* (`blkB`) if it is nonempty and not a product of
modules of two distinct factors; in degree at most two, all its factors then have one index. The
remaining components are the trivial line and the products `V_a^{(∗)} ⊗ V_b^{(∗)}` with `a ≠ b`.

"Disjoint composition types separate by the two-sided Chinese remainder argument. For blocks
sharing only the trivial type, apply the annihilator-product construction [...]: the group is
perfect, their annihilator sums are the augmentation ideal" (`family:binary-images`). For every
`g ∈ D`, the sum over the factors `a` of the elements `x_a = (g_a - 1) ∏_{b ≠ a} x_b` of
`W12Cogen.matSep_block` acts as `g - 1` on every single-factor component and as `0` on the others
(`matSep_blocks`), so the augmentation ideal separates the module of the single-factor components
from the rest (`W12Cogen.SepE`).

* `blkT`, `blkB`, `blkB_iff`, `blkB_eq_false_iff`, `idx_eq_of_blkB`: single-factor components.
* `subInst_valid`: the instance with a sub-list of the components is valid.
* `exists_sepElem`: the element `x_a` of `W12Cogen.matSep_block`, component by component.
* `matSep_blocks`: the separation.
* `exists_blks`: the blocks of a split of the shape along a predicate.
-/

namespace GroupIso.W13Cogen

open GroupIso.Classical GroupIso.W9Cogen GroupIso.W11Cogen GroupIso.W12Cogen Matrix
  GroupIso.Classical.W5Cogen GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2

/-! ### Single-factor components -/

/-- A component (as tuples) that is nonempty and not a product of two distinct factors. -/
def blkT (c : List (ℕ × Bool × ℕ)) : Bool := decide (0 < c.length) && !crossT c

/-- **A single-factor component**: nonempty, and not a product of modules of two distinct
factors. -/
def blkB (c : Component) : Bool := blkT (c.map toT)

theorem blkB_iff (c : Component) : blkB c = true ↔ c ≠ [] ∧ crossB c = false := by
  simp only [blkB, blkT, List.length_map, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.length_pos_iff]
  rfl

theorem blkB_eq_false_iff (c : Component) : blkB c = false ↔ c = [] ∨ crossB c = true := by
  rw [← Bool.not_eq_true, blkB_iff]
  cases h : crossB c <;> simp

/-- In degree at most two, the factors of a single-factor component have one index. -/
theorem idx_eq_of_blkB {c : Component} (hc : c.length ≤ 2) (h : blkB c = true) :
    ∃ a, c ≠ [] ∧ ∀ f ∈ c, f.idx = a := by
  obtain ⟨hne, hcr⟩ := (blkB_iff c).1 h
  match c, hc, hne, hcr with
  | [f], _, hne, _ => exact ⟨f.idx, hne, fun f' hf' => by rw [List.mem_singleton.1 hf']⟩
  | [f₁, f₂], _, hne, hcr =>
    have h12 : f₁.idx = f₂.idx := by
      by_contra h12
      have := (crossB_iff [f₁, f₂]).2 ⟨f₁, f₂, rfl, h12⟩
      rw [hcr] at this
      exact Bool.false_ne_true this
    refine ⟨f₁.idx, hne, fun f hf => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · rfl
    · exact h12.symm

/-- A component that is not single-factor is in no block `blockB a`. -/
theorem blockB_eq_false_of_blkB {c : Component} (h : blkB c = false) (a : ℕ) :
    blockB a c = false := by
  rcases (blkB_eq_false_iff c).1 h with rfl | hcr
  · rfl
  · obtain ⟨f₁, f₂, rfl, h12⟩ := (crossB_iff _).1 hcr
    rw [← Bool.not_eq_true, blockB_iff]
    rintro ⟨-, hf⟩
    exact h12 ((hf f₁ (by simp)).trans (hf f₂ (by simp)).symm)

/-! ### Sub-instances -/

variable {I : ReprRedInst}

/-- **The instance with a sub-list of the components** (and `P = N = 0`) is valid. -/
theorem subInst_valid (hI : I.Valid) (Z : TensorShape) (hZ : ∀ c ∈ Z, c ∈ I.shape) :
    (subInst I Z).Valid where
  prime := hI.prime
  gens_wf := hI.gens_wf
  classical := hI.classical
  factors c hc := hI.factors c (hZ c hc)
  degree := degree_le_two_of fun c hc => (TensorShape.length_le_degree (hZ c hc)).trans hI.degree
  vecs_wf v hv := by simp at hv
  P_le_N := le_refl _
  inv := by
    intro _
    have h0 : (subInst I Z).Nsp = ⊥ := by
      rw [ReprRedInst.Nsp, show (subInst I Z).N = [] from rfl, W5Cogen.spanVecs_nil,
        Submodule.bot_toAddSubgroup]
    have h0' : (subInst I Z).Psp = ⊥ := by
      rw [ReprRedInst.Psp, show (subInst I Z).P = [] from rfl, W5Cogen.spanVecs_nil,
        Submodule.bot_toAddSubgroup]
    refine ⟨?_, ?_⟩
    · rw [h0]; intro g x hx; rw [AddSubgroup.mem_bot.1 hx, map_zero]; exact zero_mem _
    · rw [h0']; intro g x hx; rw [AddSubgroup.mem_bot.1 hx, map_zero]; exact zero_mem _
  budget := hI.budget

variable [Fact I.p.Prime]

/-! ### Separation -/

/-- **The separating element of a factor, component by component** (the element of
`W12Cogen.matSep_block`): for every `g ∈ D` and every factor index `a`, some `x ∈ F_p[D]` acts as
`g - 1` on every component of the block of `a` and as `0` on every other component of degree at
most two. -/
theorem exists_sepElem (hI : I.Valid) (a : ℕ) (g : I.grp) :
    ∃ x : kD I, ∀ c : Component, c.length ≤ 2 → (∀ f ∈ c, f.idx < I.t) →
      (blockB a c = true → actM I (compRep I c) x = compRep I c g - 1) ∧
      (blockB a c = false → actM I (compRep I c) x = 0) := by
  obtain ⟨ga, hga, hgag⟩ := exists_onlyB hI a g
  choose X hXs hXa hXk using fun b : Fin I.t => exists_killer hI b.2
  let bs : List (Fin I.t) := (List.finRange I.t).filter fun b => (b : ℕ) ≠ a
  refine ⟨(MonoidAlgebra.of (ZMod I.p) I.grp ga - 1) * (bs.map X).prod,
    fun c hlen hidx => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · obtain ⟨-, hca⟩ := (blockB_iff a c).1 hc
    rw [map_mul, map_sub, map_one, actM_of, map_list_prod, List.map_map]
    have h1 : (bs.map (actM I (compRep I c) ∘ X)) = bs.map fun _ => 1 := by
      refine List.map_congr_left fun b hb => ?_
      have hba : (b : ℕ) ≠ a := by simpa [bs] using hb
      rw [Function.comp_apply, actM_eq_aug c (fun f hf => by rw [hca f hf]; exact Ne.symm hba)
        (X b) (hXs b), hXa b, one_smul]
    rw [h1, List.map_const', List.prod_replicate, one_pow, mul_one,
      compRep_congr (g := ga) (g' := g) c fun f hf => by rw [hca f hf, hgag]]
  · have hnb : ¬ (c ≠ [] ∧ ∀ f ∈ c, f.idx = a) := by
      rw [← blockB_iff]; simp [hc]
    rw [map_mul, map_sub, map_one, actM_of, map_list_prod]
    by_cases hna : ∀ f ∈ c, f.idx ≠ a
    · rw [compRep_eq_one hga c hna, sub_self, zero_mul]
    · push Not at hna
      obtain ⟨f, hf, hfa⟩ := hna
      have hne : c ≠ [] := List.ne_nil_of_mem hf
      push Not at hnb
      obtain ⟨f', hf', hf'a⟩ := hnb hne
      -- `c = [f₁, f₂]` with the indices `a` and `b ≠ a`
      obtain ⟨f₁, f₂, rfl, b, hb, h12⟩ : ∃ f₁ f₂ : Factor, c = [f₁, f₂] ∧ ∃ b, b ≠ a ∧
          ((f₁.idx ≠ b ∧ f₂.idx = b) ∨ (f₁.idx = b ∧ f₂.idx ≠ b)) := by
        match c, hlen, hf, hf' with
        | [f₀], _, hf, hf' =>
          simp only [List.mem_singleton] at hf hf'
          subst hf hf'
          exact absurd hfa hf'a
        | [f₁, f₂], _, hf, hf' =>
          refine ⟨f₁, f₂, rfl, ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hf'
          rcases hf with rfl | rfl <;> rcases hf' with rfl | rfl
          · exact absurd hfa hf'a
          · exact ⟨f'.idx, hf'a, Or.inl ⟨fun h => hf'a (h ▸ hfa), rfl⟩⟩
          · exact ⟨f'.idx, hf'a, Or.inr ⟨rfl, fun h => hf'a (h ▸ hfa)⟩⟩
          · exact absurd hfa hf'a
      have hbt : b < I.t := by
        rcases h12 with ⟨-, h⟩ | ⟨h, -⟩
        · exact h ▸ hidx f₂ (by simp)
        · exact h ▸ hidx f₁ (by simp)
      have hmem : (0 : Matrix _ _ (ZMod I.p)) ∈ bs.map (actM I (compRep I [f₁, f₂]) ∘ X) := by
        refine List.mem_map.2 ⟨⟨b, hbt⟩, ?_, ?_⟩
        · simp [bs, hb]
        · exact actM_cross_zero (X ⟨b, hbt⟩) (hXs _) (hXk _) f₁ f₂ h12
      rw [List.map_map, List.prod_eq_zero hmem, mul_zero]

/-- **The single-factor components are separated from the rest by the augmentation ideal**
(`family:binary-images`): for every `g ∈ D`, `x = ∑_a x_a` (with `x_a` of `exists_sepElem`) acts
as `g - 1` on the single-factor components and as `0` on the trivial line and the products of
two distinct factors. -/
theorem matSep_blocks (hI : I.Valid) (Z : TensorShape)
    (hZ : ∀ c ∈ Z, c.length ≤ 2 ∧ ∀ f ∈ c, f.idx < I.t) :
    MatSep I (Z.filter blkB) (Z.filter fun c => !blkB c) := by
  intro g
  choose X hX using fun a : Fin I.t => exists_sepElem hI a g
  refine ⟨∑ a, X a, ?_, ?_⟩
  · refine act_shape_sub_one I g _ _ fun c hc => ?_
    have hcZ := List.mem_filter.1 hc
    obtain ⟨hlen, hidx⟩ := hZ c hcZ.1
    obtain ⟨a₀, hne, ha₀⟩ := idx_eq_of_blkB hlen hcZ.2
    have ha₀t : a₀ < I.t := by
      obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil c hne
      rw [← ha₀ f hf]
      exact hidx f hf
    rw [map_sum, Finset.sum_eq_single ⟨a₀, ha₀t⟩]
    · exact ((hX _) c hlen hidx).1 ((blockB_iff _ c).2 ⟨hne, ha₀⟩)
    · intro b _ hb
      refine ((hX b) c hlen hidx).2 ?_
      rw [← Bool.not_eq_true, blockB_iff]
      rintro ⟨-, hb'⟩
      obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil c hne
      exact hb (Fin.ext ((hb' f hf).symm.trans (ha₀ f hf)))
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine act_shape_zero I _ _ fun c hc => ?_
    have hcZ := List.mem_filter.1 hc
    obtain ⟨hlen, hidx⟩ := hZ c hcZ.1
    rw [map_sum]
    exact Finset.sum_eq_zero fun b _ =>
      ((hX b) c hlen hidx).2 (blockB_eq_false_of_blkB (by simpa using hcZ.2) b)

/-! ### Blocks of a split -/

/-- **The two blocks of the split of the shape along a predicate** (`W11Cogen.shSplit_filter`),
as embeddings and projections compatible with `D` whose images add up to `M`. -/
theorem exists_blks (P : Component → Bool) :
    ∃ (b₁ : Blk I (I.shape.filter P)) (b₂ : Blk I (I.shape.filter fun c => !P c)),
      ∀ y, b₁.put (b₁.get y) + b₂.put (b₂.get y) = y := by
  obtain ⟨B, hB⟩ := shSplit_filter I P I.shape
  exact ⟨⟨B.put₁, B.get₁, B.get₁_put₁, fun g y => BiData.put₁_rep hB g y⟩,
    ⟨B.put₂, B.get₂, B.get₂_put₂, fun g y => BiData.put₂_rep hB g y⟩, B.put_get⟩

end GroupIso.W13Cogen
