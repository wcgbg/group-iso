import GroupIso.MatrixGroup.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Blocks from minimal dependencies: the mathematics

The linear algebra behind the block search in the proof of `thm:group-1`.
Let `U/L` be a factor of an invariant flag and `Ω ⊆ U` a set of vectors. Choose `b_0, …, b_{n-1}`
in `Ω`, independent modulo `L`, with `U = L + span b`, and write every `x ∈ Ω` modulo `L` in this
basis, `x ≡ Σ_k coef x k • b_k`. The *support* of `x` is the set of `k` with `coef x k ≠ 0`; it
is the fundamental circuit of `x` without `x` itself. A set `T` of indices is *closed*
(`IsClosedCls`) when every support meeting `T` lies in `T`. The connected components of the graph
of fundamental circuits are the minimal nonempty closed sets; they partition the indices
(`thm:group-1`). This file proves, for any such partition `cls` (`ClsHyp`):

* `ClsHyp.decomp`: the spans `blk a = L + span(b '' cls a)` decompose `U/L` (`thm:group-1`);
* `ClsHyp.refine`: if `{Z_c}` is any family of subspaces, independent modulo `L`, such that every
  vector of `Ω` lies in some `Z_c`, then every block lies in some `Z_c` (`thm:group-1`: minimal dependencies lie in a single summand);
* `ClsHyp.permuted`, `ClsHyp.transitive`: when `Ω` is an orbit of `H`, the blocks are permuted
  transitively by `H` (`thm:group-1`);
* `primitive_of_min`: if the blocks `W` of a system have the least dimension among the blocks
  through the seeds of all such systems, the block stabilisers act irreducibly and linearly
  primitively (`thm:group-1`). This replaces the recursion into a block stabiliser of
  `thm:group-1` by a choice of seed of least block dimension: the system of a seed in a
  block of a refinement refines it.
* `irreducible_of_min`: the invariant span of least dimension over a flag term is an irreducible
  step (`thm:group-1`).
-/

namespace GroupIso.MatrixGroup.Alg

open Submodule Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A family of subspaces is independent modulo `L`. -/
def IsIndepRel {ι : Type*} (L : Submodule K V) (Z : ι → Submodule K V) : Prop :=
  ∀ c, Z c ⊓ (L ⊔ ⨆ (c' : ι) (_ : c' ≠ c), Z c') ≤ L

theorem isIndepRel_of_decomp {k : ℕ} {L U : Submodule K V} {Y : Fin k → Submodule K V}
    (h : IsDecompRel L U Y) : IsIndepRel L Y :=
  fun c => (h.2.2 c).le

/-- Two subspaces containing `L` and meeting in `L` are independent modulo `L`. -/
theorem isIndepRel_bool {L Z₀ Z₁ : Submodule K V} (h0 : L ≤ Z₀) (h1 : L ≤ Z₁)
    (h : Z₀ ⊓ Z₁ ≤ L) : IsIndepRel L (fun c : Bool => if c then Z₀ else Z₁) := by
  have key : ∀ c : Bool, (⨆ (c' : Bool) (_ : c' ≠ c), (if c' then Z₀ else Z₁)) =
      if c then Z₁ else Z₀ := by
    intro c
    apply le_antisymm
    · refine iSup_le fun c' => iSup_le fun hc => ?_
      cases c <;> cases c' <;> simp_all
    · cases c
      · exact le_iSup₂_of_le (f := fun (c' : Bool) (_ : c' ≠ false) =>
          (if c' then Z₀ else Z₁)) true (by simp) (by simp)
      · exact le_iSup₂_of_le (f := fun (c' : Bool) (_ : c' ≠ true) =>
          (if c' then Z₀ else Z₁)) false (by simp) (by simp)
  intro c
  rw [key c]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, sup_eq_right.2 h0]
    rw [inf_comm]; exact h
  · simp only [↓reduceIte, sup_eq_right.2 h1]
    exact h

theorem map_eq_of_invariant {H : Subgroup (GLin K V)} {L : Submodule K V} (hL : IsInvariant H L) {g : GLin K V} (hg : g ∈ H) :
    L.map (g : V →ₗ[K] V) = L := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩; exact hL g hg v hv
  · intro v hv
    refine ⟨((g⁻¹ : GLin K V) : V →ₗ[K] V) v, hL _ (H.inv_mem hg) v hv, ?_⟩
    show ((g * g⁻¹ : GLin K V) : V →ₗ[K] V) v = v
    rw [mul_inv_cancel]; rfl

theorem glin_injective (g : GLin K V) : Function.Injective (g : V →ₗ[K] V) := by
  intro v w hvw
  have : ((g⁻¹ * g : GLin K V) : V →ₗ[K] V) v = ((g⁻¹ * g : GLin K V) : V →ₗ[K] V) w := by
    show ((g⁻¹ : GLin K V) : V →ₗ[K] V) ((g : V →ₗ[K] V) v) =
      ((g⁻¹ : GLin K V) : V →ₗ[K] V) ((g : V →ₗ[K] V) w)
    rw [hvw]
  rwa [inv_mul_cancel] at this


section Classes

variable {n m : ℕ} {J : Type*} (L U : Submodule K V) (b : Fin n → V) (ω : J → V) (coef : J → Fin n → K)

/-- A set `T` of indices is closed: every support (of a vector `ω j` of `Ω`) meeting `T` lies in
`T`. -/
def IsClosedCls (T : Set (Fin n)) : Prop :=
  ∀ j, (∃ k ∈ T, coef j k ≠ 0) → ∀ k, coef j k ≠ 0 → k ∈ T

/-- The block of a class: `L + span(b '' cls a)`. -/
def blk (cls : Fin m → Set (Fin n)) (a : Fin m) : Submodule K V := L ⊔ span K (b '' cls a)

/-- The hypotheses on the data of a block system: `Ω` is listed by `ω`, `b` is a basis of `U`
modulo `L` drawn from `Ω`, `coef j` gives coordinates modulo `L` of `ω j`, and `cls` partitions
the indices into minimal nonempty closed sets. -/
structure ClsHyp (cls : Fin m → Set (Fin n)) : Prop where
  indep : LinearIndependent K (L.mkQ ∘ b)
  memΩ : ∀ k, ∃ j, ω j = b k
  coef_mem : ∀ j, ω j - ∑ k, coef j k • b k ∈ L
  le : ∀ k, b k ∈ U
  span_ge : U ≤ L ⊔ span K (Set.range b)
  hLU : L ≤ U
  cover : ∀ k, ∃ a, k ∈ cls a
  disj : ∀ a a', a ≠ a' → Disjoint (cls a) (cls a')
  ne : ∀ a, (cls a).Nonempty
  closed : ∀ a, IsClosedCls coef (cls a)
  minimal : ∀ a T, IsClosedCls coef T → (∃ k ∈ cls a, k ∈ T) → cls a ⊆ T

variable {L U b ω coef}

theorem map_mkQ_sup_span (s : Set (Fin n)) :
    (L ⊔ span K (b '' s)).map L.mkQ = span K ((L.mkQ ∘ b) '' s) := by
  rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span, Set.image_comp]

/-- Spans of disjoint sets of a basis modulo `L` meet in `L`. -/
theorem inf_le_of_disjoint (hind : LinearIndependent K (L.mkQ ∘ b)) {s t : Set (Fin n)}
    (hst : Disjoint s t) : (L ⊔ span K (b '' s)) ⊓ (L ⊔ span K (b '' t)) ≤ L := by
  intro v ⟨hs, ht⟩
  have h1 : L.mkQ v ∈ span K ((L.mkQ ∘ b) '' s) := by
    rw [← map_mkQ_sup_span]; exact Submodule.mem_map_of_mem hs
  have h2 : L.mkQ v ∈ span K ((L.mkQ ∘ b) '' t) := by
    rw [← map_mkQ_sup_span]; exact Submodule.mem_map_of_mem ht
  have h0 := (Submodule.disjoint_def.1 (hind.disjoint_span_image hst)) _ h1 h2
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0

theorem not_mem_of_indep (hind : LinearIndependent K (L.mkQ ∘ b)) (k : Fin n) : b k ∉ L := by
  intro h
  apply hind.ne_zero k
  simp only [Function.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact h

namespace ClsHyp

variable {cls : Fin m → Set (Fin n)} (h : ClsHyp L U b ω coef cls)
include h

omit h in
theorem mem_blk {a : Fin m} {k : Fin n} (hk : k ∈ cls a) : b k ∈ blk L b cls a :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨k, hk, rfl⟩)

omit h in
theorem le_blk (a : Fin m) : L ≤ blk L b cls a := le_sup_left

theorem lt_blk (a : Fin m) : L < blk L b cls a := by
  obtain ⟨k, hk⟩ := h.ne a
  exact lt_of_le_of_ne (le_blk a) fun he =>
    not_mem_of_indep h.indep k (he ▸ mem_blk hk)

theorem blk_le (a : Fin m) : blk L b cls a ≤ U :=
  sup_le h.hLU (Submodule.span_le.2 fun _ ⟨k, _, hk⟩ => hk ▸ h.le k)

theorem blk_inf_le {a a' : Fin m} (ha : a ≠ a') : blk L b cls a ⊓ blk L b cls a' ≤ L :=
  inf_le_of_disjoint h.indep (h.disj a a' ha)

theorem blk_inj {a a' : Fin m} (hle : blk L b cls a ≤ blk L b cls a') : a = a' := by
  by_contra ha
  have : blk L b cls a ≤ L := le_trans (le_inf le_rfl hle) (h.blk_inf_le ha)
  exact (h.lt_blk a).not_ge this

/-- **The blocks decompose `U/L`** (`thm:group-1`). -/
theorem decomp : IsDecompRel L U (blk L b cls) := by
  refine ⟨fun a => ⟨h.lt_blk a, h.blk_le a⟩, le_antisymm ?_ ?_, fun a => le_antisymm ?_ ?_⟩
  · exact sup_le h.hLU (iSup_le h.blk_le)
  · refine h.span_ge.trans (sup_le le_sup_left (Submodule.span_le.2 ?_))
    rintro _ ⟨k, rfl⟩
    obtain ⟨a, ha⟩ := h.cover k
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem a (mem_blk ha))
  · have hle : (L ⊔ ⨆ (b' : Fin m) (_ : b' ≠ a), blk L b cls b') ≤
        L ⊔ span K (b '' ⋃ (b' : Fin m) (_ : b' ≠ a), cls b') := by
      refine sup_le le_sup_left (iSup₂_le fun b' _ => sup_le le_sup_left ?_)
      rename_i hb'
      exact le_sup_of_le_right (Submodule.span_mono (Set.image_mono
        (Set.subset_iUnion₂ (s := fun (b'' : Fin m) (_ : b'' ≠ a) => cls b'') b' hb')))
    refine (inf_le_inf_left _ hle).trans (inf_le_of_disjoint h.indep ?_)
    rw [Set.disjoint_iUnion_right]
    intro b'
    rw [Set.disjoint_iUnion_right]
    intro hb
    exact h.disj a b' (Ne.symm hb)
  · exact le_inf (le_blk a) le_sup_left

/-- Supports are monochromatic for a decomposition: if `ω j ∈ Z_c`, every basis vector in the
support of `ω j` lies in `Z_c` (`thm:group-1`). -/
theorem support_mem {ι : Type*} (Z : ι → Submodule K V) (hL : ∀ c, L ≤ Z c)
    (hZ : IsIndepRel L Z) (col : Fin n → ι) (hcol : ∀ k, b k ∈ Z (col k))
    (j : J) {c : ι} (hxc : ω j ∈ Z c) (k : Fin n) (hk : coef j k ≠ 0) :
    b k ∈ Z c := by
  classical
  set y : V := ∑ k, (if col k ≠ c then coef j k else 0) • b k with hy
  have hy1 : y ∈ Z c := by
    have e : y = (ω j - ∑ k, (if col k ≠ c then 0 else coef j k) • b k) -
        (ω j - ∑ k, coef j k • b k) := by
      rw [hy, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [e]
    refine (Z c).sub_mem ((Z c).sub_mem hxc (Submodule.sum_mem _ fun k _ => ?_))
      (hL c (h.coef_mem j))
    split_ifs with hk
    · simp
    · push Not at hk
      exact (Z c).smul_mem _ (hk ▸ hcol k)
  have hy2 : y ∈ L ⊔ ⨆ (c' : ι) (_ : c' ≠ c), Z c' := by
    refine Submodule.mem_sup_right (Submodule.sum_mem _ fun k _ => ?_)
    split_ifs with hk
    · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (col k)
        (Submodule.mem_iSup_of_mem hk (hcol k)))
    · simp
  have hyL : y ∈ L := hZ c ⟨hy1, hy2⟩
  have hq : ∑ k, (if col k ≠ c then coef j k else 0) • (L.mkQ ∘ b) k = 0 := by
    have : L.mkQ y = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hyL
    rw [hy, map_sum] at this
    simpa only [map_smul, Function.comp_apply] using this
  have := Fintype.linearIndependent_iff.1 h.indep _ hq k
  by_cases hck : col k = c
  · exact hck ▸ hcol k
  · simp only [ne_eq, hck, not_false_eq_true, ↓reduceIte] at this
    exact absurd this hk

/-- **Refinement** (`thm:group-1`): if `{Z_c}` is independent modulo `L`, contains `L`, and
covers `Ω`, every block lies in some `Z_c`. -/
theorem refine {ι : Type*} (Z : ι → Submodule K V) (hL : ∀ c, L ≤ Z c) (hZ : IsIndepRel L Z)
    (hcov : ∀ j, ∃ c, ω j ∈ Z c) (a : Fin m) : ∃ c, blk L b cls a ≤ Z c := by
  have hcovb : ∀ k, ∃ c, b k ∈ Z c := fun k => by
    obtain ⟨j, hj⟩ := h.memΩ k
    exact hj ▸ hcov j
  choose col hcol using hcovb
  have hdisj : ∀ {c c' : ι}, c ≠ c' → ∀ v, v ∈ Z c → v ∈ Z c' → v ∈ L := by
    intro c c' hcc v hv hv'
    refine hZ c ⟨hv, Submodule.mem_sup_right ?_⟩
    exact Submodule.mem_iSup_of_mem c' (Submodule.mem_iSup_of_mem (Ne.symm hcc) hv')
  obtain ⟨k₀, hk₀⟩ := h.ne a
  refine ⟨col k₀, sup_le (hL _) (Submodule.span_le.2 ?_)⟩
  have hT : IsClosedCls coef {k | b k ∈ Z (col k₀)} := by
    rintro x ⟨k, hkT, hkx⟩ k' hk'
    obtain ⟨c', hxc'⟩ := hcov x
    have h1 := h.support_mem Z hL hZ col hcol x hxc' k hkx
    have hcc : col k₀ = c' := by
      by_contra hne
      exact not_mem_of_indep h.indep k (hdisj hne _ hkT h1)
    show b k' ∈ Z (col k₀)
    rw [hcc]
    exact h.support_mem Z hL hZ col hcol x hxc' k' hk'
  have hsub := h.minimal a _ hT ⟨k₀, hk₀, hcol k₀⟩
  rintro _ ⟨k, hk, rfl⟩
  exact hsub hk

/-- Every vector of `Ω` outside `L` lies in a block. -/
theorem mem_some_blk (j : J) (hxL : ω j ∉ L) : ∃ a, ω j ∈ blk L b cls a := by
  classical
  have hne : ∃ k, coef j k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hxL
    have := h.coef_mem j
    simpa [hall] using this
  obtain ⟨k, hk⟩ := hne
  obtain ⟨a, ha⟩ := h.cover k
  refine ⟨a, ?_⟩
  have hsupp := h.closed a j ⟨k, ha, hk⟩
  have e : ω j = (ω j - ∑ k, coef j k • b k) + ∑ k, coef j k • b k := by abel
  rw [e]
  refine Submodule.add_mem _ (le_blk a (h.coef_mem j)) (Submodule.sum_mem _ fun k' _ => ?_)
  by_cases hk' : coef j k' = 0
  · simp [hk']
  · exact Submodule.smul_mem _ _ (mem_blk (hsupp k' hk'))

/-- Two blocks through a vector outside `L` are equal. -/
theorem eq_of_mem {a a' : Fin m} {x : V} (hx : x ∉ L) (ha : x ∈ blk L b cls a)
    (ha' : x ∈ blk L b cls a') : a = a' := by
  by_contra hne
  exact hx (h.blk_inf_le hne ⟨ha, ha'⟩)

section Group

variable (H : Subgroup (GLin K V))

theorem indepRel_map (hL : IsInvariant H L) {g : GLin K V} (hg : g ∈ H) :
    IsIndepRel L (fun a => (blk L b cls a).map (g : V →ₗ[K] V)) := by
  intro c
  have hinj := glin_injective g
  have hmap : (blk L b cls c).map (g : V →ₗ[K] V) ⊓
      (L ⊔ ⨆ (c' : Fin m) (_ : c' ≠ c), (blk L b cls c').map (g : V →ₗ[K] V)) =
      (blk L b cls c ⊓ (L ⊔ ⨆ (c' : Fin m) (_ : c' ≠ c), blk L b cls c')).map
        (g : V →ₗ[K] V) := by
    rw [Submodule.map_inf _ hinj, Submodule.map_sup, map_eq_of_invariant hL hg,
      Submodule.map_iSup]
    simp_rw [Submodule.map_iSup]
  rw [hmap]
  calc _ ≤ L.map (g : V →ₗ[K] V) := Submodule.map_mono ((isIndepRel_of_decomp h.decomp) c)
    _ = L := map_eq_of_invariant hL hg

/-- **The blocks are permuted by `H`** when `Ω` is `H`-invariant and avoids `L` (`thm:group-1`). -/
theorem permuted (hL : IsInvariant H L) (hΩ : ∀ g ∈ H, ∀ j, ∃ j', (g : V →ₗ[K] V) (ω j) = ω j')
    (hΩL : ∀ j, ω j ∉ L) : IsPermutedBy H (blk L b cls) := by
  intro g hg a
  -- `blk a ≤ g⁻¹ blk c` for some `c`, and `blk c ≤ g blk a'` for some `a'`.
  have hcov : ∀ {t : GLin K V}, t ∈ H → ∀ j, ∃ c, ω j ∈ (blk L b cls c).map (t : V →ₗ[K] V) := by
    intro t ht j
    obtain ⟨j', hj'⟩ := hΩ _ (H.inv_mem ht) j
    obtain ⟨c, hc⟩ := h.mem_some_blk j' (hΩL j')
    refine ⟨c, _, hc, ?_⟩
    rw [← hj']
    show ((t * t⁻¹ : GLin K V) : V →ₗ[K] V) (ω j) = ω j
    rw [mul_inv_cancel]; rfl
  have hLe : ∀ {t : GLin K V}, t ∈ H → ∀ c, L ≤ (blk L b cls c).map (t : V →ₗ[K] V) := by
    intro t ht c
    calc L = L.map (t : V →ₗ[K] V) := (map_eq_of_invariant hL ht).symm
      _ ≤ _ := Submodule.map_mono le_sup_left
  obtain ⟨c, hc⟩ := h.refine _ (hLe (H.inv_mem hg)) (h.indepRel_map H hL (H.inv_mem hg))
    (hcov (H.inv_mem hg)) a
  obtain ⟨a', ha'⟩ := h.refine _ (hLe hg) (h.indepRel_map H hL hg) (hcov hg) c
  have h1 : (blk L b cls a).map (g : V →ₗ[K] V) ≤ blk L b cls c := by
    have := Submodule.map_mono (f := (g : V →ₗ[K] V)) hc
    rwa [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Module.End.one_eq_id, Submodule.map_id] at this
  have h2 : (blk L b cls a).map (g : V →ₗ[K] V) ≤ (blk L b cls a').map (g : V →ₗ[K] V) :=
    h1.trans ha'
  rw [Submodule.map_le_map_iff_of_injective (glin_injective g)] at h2
  obtain rfl := h.blk_inj h2
  exact ⟨c, le_antisymm h1 ha'⟩

/-- **The blocks are permuted transitively** when `Ω` is an orbit (`thm:group-1`). -/
theorem transitive (hL : IsInvariant H L) (hΩ : ∀ g ∈ H, ∀ j, ∃ j', (g : V →ₗ[K] V) (ω j) = ω j')
    (hΩL : ∀ j, ω j ∉ L) (horb : ∀ j j', ∃ g ∈ H, (g : V →ₗ[K] V) (ω j) = ω j') :
    IsTransitiveOn H (blk L b cls) := by
  intro a a'
  obtain ⟨k, hk⟩ := h.ne a
  obtain ⟨k', hk'⟩ := h.ne a'
  obtain ⟨j, hj⟩ := h.memΩ k
  obtain ⟨j', hj'⟩ := h.memΩ k'
  obtain ⟨g, hg, hgk⟩ := horb j j'
  rw [hj, hj'] at hgk
  obtain ⟨c, hc⟩ := h.permuted H hL hΩ hΩL g hg a
  refine ⟨g, hg, ?_⟩
  have hmem : b k' ∈ blk L b cls c := hc ▸ ⟨b k, mem_blk hk, hgk⟩
  rw [hc, h.eq_of_mem (not_mem_of_indep h.indep k') hmem (mem_blk hk')]

end Group

end ClsHyp

end Classes

theorem finrank_map_glin (g : GLin K V) (W : Submodule K V) :
    finrank K (W.map (g : V →ₗ[K] V)) = finrank K W :=
  LinearEquiv.finrank_map_eq (LinearMap.GeneralLinearGroup.generalLinearEquiv K V g) W

/-- Transitively permuted subspaces have equal dimensions. -/
theorem finrank_eq_of_transitive {H : Subgroup (GLin K V)} {m : ℕ} {W : Fin m → Submodule K V}
    (hW : IsTransitiveOn H W) (a a' : Fin m) : finrank K (W a) = finrank K (W a') := by
  obtain ⟨g, -, hg⟩ := hW a a'
  rw [← hg, finrank_map_glin]

/-! ### Primitivity from a seed of least block dimension -/

section Primitive

variable [FiniteDimensional K V]

/-- **Primitive blocks from a seed of least block dimension** (`thm:group-1`). Let `W` be a
system of blocks of `U/L`, permuted by `H`, all of dimension `cstar`. Suppose every `x ∈ U \ L`
lies in a subspace `Y` of dimension at least `cstar` that lies in one part of every two-part
decomposition modulo `L` covering the orbit `H x` (the block through `x` of the system of the seed
`x`, by `ClsHyp.refine`). Then every block stabiliser acts irreducibly and linearly primitively on
its block. -/
theorem primitive_of_min (H : Subgroup (GLin K V)) {L U : Submodule K V} {m : ℕ}
    {W : Fin m → Submodule K V} (hW : IsDecompRel L U W) (hperm : IsPermutedBy H W)
    (cstar : ℕ) (hc : ∀ j, finrank K (W j) = cstar)
    (seed : ∀ x ∈ U, x ∉ L → ∃ Y : Submodule K V, x ∈ Y ∧ cstar ≤ finrank K Y ∧
      ∀ Z₀ Z₁ : Submodule K V, L ≤ Z₀ → L ≤ Z₁ → Z₀ ⊓ Z₁ ≤ L →
        (∀ g ∈ H, (g : V →ₗ[K] V) x ∈ Z₀ ∨ (g : V →ₗ[K] V) x ∈ Z₁) → Y ≤ Z₀ ∨ Y ≤ Z₁)
    (j : Fin m) : IsLinearlyPrimitiveRel (stabSub H (W j)) L (W j) := by
  set Wrest : Submodule K V := L ⊔ ⨆ (j' : Fin m) (_ : j' ≠ j), W j' with hWrest
  have hWj : W j ⊓ Wrest = L := hW.2.2 j
  have hLWrest : L ≤ Wrest := le_sup_left
  have hLWj : L < W j := (hW.1 j).1
  have hWjU : W j ≤ U := (hW.1 j).2
  -- the image of a vector of `W j` under `g ∈ H` lies in `W j` (and `g` stabilises `W j`) or in
  -- `Wrest`
  have himg : ∀ g ∈ H, (g ∈ stabSub H (W j)) ∨
      ∀ x ∈ W j, (g : V →ₗ[K] V) x ∈ Wrest := by
    intro g hg
    obtain ⟨j', hj'⟩ := hperm g hg j
    by_cases hjj : j' = j
    · subst hjj; exact Or.inl ⟨hg, hj'⟩
    · refine Or.inr fun x hx => Submodule.mem_sup_right ?_
      have : (g : V →ₗ[K] V) x ∈ W j' := hj' ▸ Submodule.mem_map_of_mem hx
      exact Submodule.mem_iSup_of_mem j' (Submodule.mem_iSup_of_mem hjj this)
  refine ⟨⟨hLWj, fun X hX hLX hXW => ?_⟩, fun k hk Xs hXs hXperm => ?_⟩
  · -- irreducibility
    by_cases hXL : X = L
    · exact Or.inl hXL
    right
    obtain ⟨x, hxX, hxL⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hLX (Ne.symm hXL))
    obtain ⟨Y, hxY, hcY, hY⟩ := seed x (hWjU (hXW hxX)) hxL
    have hXinf : X ⊓ Wrest ≤ L := (inf_le_inf_right _ hXW).trans hWj.le
    rcases hY X Wrest hLX hLWrest hXinf (fun g hg => by
        rcases himg g hg with hs | hs
        · exact Or.inl (hX g hs x hxX)
        · exact Or.inr (hs x (hXW hxX))) with hYX | hYW
    · apply Submodule.eq_of_le_of_finrank_eq hXW
      apply le_antisymm (Submodule.finrank_mono hXW)
      rw [hc j]
      exact hcY.trans (Submodule.finrank_mono hYX)
    · exact absurd (hXinf ⟨hxX, hYW hxY⟩) hxL
  · -- linear primitivity
    have h0 : 0 < k := by omega
    have h1 : 1 < k := by omega
    set X0 := Xs ⟨0, h0⟩
    set Xrest : Submodule K V := L ⊔ ⨆ (a : Fin k) (_ : a ≠ ⟨0, h0⟩), Xs a with hXrest
    have hX0 : X0 ⊓ Xrest = L := hXs.2.2 ⟨0, h0⟩
    have hLX0 : L < X0 := (hXs.1 _).1
    have hX0W : X0 ≤ W j := (hXs.1 _).2
    have hXrestW : Xrest ≤ W j := sup_le hLWj.le (iSup₂_le fun a _ => (hXs.1 a).2)
    -- `X0` is a proper part of `W j`
    have hX0lt : X0 < W j := by
      refine lt_of_le_of_ne hX0W fun he => ?_
      have hX1 := hXs.2.2 ⟨1, h1⟩
      have hle : Xs ⟨1, h1⟩ ≤ L ⊔ ⨆ (a : Fin k) (_ : a ≠ ⟨1, h1⟩), Xs a := by
        refine le_sup_of_le_right (le_iSup₂_of_le (f := fun (a : Fin k) (_ : a ≠ ⟨1, h1⟩) =>
          Xs a) ⟨0, h0⟩ (by simp [Fin.ext_iff]) ?_)
        show Xs ⟨1, h1⟩ ≤ X0
        rw [he]; exact (hXs.1 _).2
      have : Xs ⟨1, h1⟩ ≤ L := by
        rw [← hX1]; exact le_inf le_rfl hle
      exact (hXs.1 ⟨1, h1⟩).1.not_ge this
    obtain ⟨x, hxX, hxL⟩ := IsConcreteLE.exists_of_lt hLX0
    obtain ⟨Y, hxY, hcY, hY⟩ := seed x (hWjU (hX0W hxX)) hxL
    have hinf : X0 ⊓ (Xrest ⊔ Wrest) ≤ L := by
      rintro v ⟨hv0, hv⟩
      obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
      have hwW : w ∈ W j := by
        have : w = (a + w) - a := by abel
        rw [this]; exact (W j).sub_mem (hX0W hv0) (hXrestW ha)
      have hwL : w ∈ L := hWj.le ⟨hwW, hw⟩
      have : a + w ∈ Xrest := Xrest.add_mem ha (le_sup_left (a := L) hwL)
      exact hX0.le ⟨hv0, this⟩
    rcases hY X0 (Xrest ⊔ Wrest) hLX0.le (le_sup_of_le_right hLWrest) hinf (fun g hg => by
        rcases himg g hg with hs | hs
        · obtain ⟨b', hb'⟩ := hXperm g hs ⟨0, h0⟩
          have hgx : (g : V →ₗ[K] V) x ∈ Xs b' := hb' ▸ Submodule.mem_map_of_mem hxX
          by_cases hb0 : b' = ⟨0, h0⟩
          · subst hb0; exact Or.inl hgx
          · exact Or.inr (le_sup_left (a := Xrest) (Submodule.mem_sup_right
              (Submodule.mem_iSup_of_mem b' (Submodule.mem_iSup_of_mem hb0 hgx))))
        · exact Or.inr (Submodule.mem_sup_right (hs x (hX0W hxX)))) with hYX | hYW
    · have := Submodule.finrank_lt_finrank_of_lt hX0lt
      have := Submodule.finrank_mono hYX
      have := hc j
      omega
    · exact hxL (hinf ⟨hxX, hYW hxY⟩)

end Primitive

/-! ### Irreducible steps from an invariant span of least dimension -/

/-- **An irreducible step** (`thm:group-1`): if every `x ∉ L` lies in a subspace `E_x` of
dimension at least `dim U` that lies in every invariant subspace containing `L` and `x`, then no
invariant subspace lies strictly between `L` and `U`. -/
theorem irreducible_of_min [FiniteDimensional K V] (H : Subgroup (GLin K V))
    {L U : Submodule K V} (hLU : L < U)
    (hmin : ∀ x, x ∉ L → ∃ E : Submodule K V, finrank K U ≤ finrank K E ∧
      ∀ W, IsInvariant H W → L ≤ W → x ∈ W → E ≤ W) :
    IsIrreducibleRel H L U := by
  refine ⟨hLU, fun W hW hLW hWU => ?_⟩
  by_cases hWL : W = L
  · exact Or.inl hWL
  right
  obtain ⟨x, hxW, hxL⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hLW (Ne.symm hWL))
  obtain ⟨E, hE, hEW⟩ := hmin x hxL
  exact Submodule.eq_of_le_of_finrank_eq hWU (le_antisymm (Submodule.finrank_mono hWU)
    (hE.trans (Submodule.finrank_mono (hEW W hW hLW hxW))))

end GroupIso.MatrixGroup.Alg
