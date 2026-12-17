import GroupIso.GroupIsoSec.ModuleTransport.IsoAlg
import Mathlib.Combinatorics.Hall.Basic

/-!
# Isomorphism types of simple summands, twisting, and Krull–Schmidt for sums of simples

`group:matching-sums-simple-modules`, in the proof of `group:module-transport`. Simple summands are given as in
`Mult.lean`: a representation `θ : G → Mat_a(K)` with a projection `E` onto a simple summand
(`SimpleProj`), and `IsoSum θ₁ θ₂ E F` says that the two summands are isomorphic.

* `isoSum_refl`, `isoSum_symm`, `isoSum_trans3`: `IsoSum` is an equivalence on simple summands;
* `simpleProj_comp`, `idem_comp`, `isoSum_comp_iff`: twisting by a surjective endomorphism of `G`
  (`g[S] = [S ∘ β_g⁻¹]`, `group:matching-sums-simple-modules`) keeps simple summands and their isomorphisms;
* `card_isoSum_eq`: the multiplicity of a simple type in a module is intrinsic (`group:matching-sums-simple-modules`);
* `exists_iso_of_card_le`: Krull–Schmidt for sums of simples (`group:matching-sums-simple-modules`, "twisting `M`
  yields a module isomorphic to `M'` precisely when the two subsets match"): if every type occurs
  in the second module at least as often as in the first, the modules are isomorphic, by Hall's
  marriage theorem and `iso_of_matching`;
* `Idem.card_le`: a decomposition of `K^a` has at most `a` summands.
-/

namespace GroupIso.GroupIsoSec.ModAlg2

open GroupIso.GroupIsoSec.ModAlg Matrix Module

variable {K : Type*} [Field K] {G : Type*} [Monoid G] {a : ℕ}

/-! ### `IsoSum` is an equivalence -/

theorem isoSum_refl {θ : G →* Matrix (Fin a) (Fin a) K} {E : Matrix (Fin a) (Fin a) K}
    (hE : SimpleProj θ E) : IsoSum θ θ E E :=
  ⟨E, ⟨by rw [hE.idem, hE.idem], hE.comm⟩, hE.ne_zero⟩

theorem isoSum_symm {θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) K} {E F : Matrix (Fin a) (Fin a) K}
    (hE : SimpleProj θ₁ E) (hF : SimpleProj θ₂ F) (h : IsoSum θ₁ θ₂ E F) : IsoSum θ₂ θ₁ F E := by
  obtain ⟨X, hX, h0⟩ := h
  obtain ⟨Y, hY, hYX, -⟩ := schur_pair hE hF hX h0
  refine ⟨Y, hY, fun hY0 => hE.ne_zero ?_⟩
  rw [← hYX, hY0, Matrix.zero_mul]

theorem isoSum_trans3 {θ₁ θ₂ θ₃ : G →* Matrix (Fin a) (Fin a) K}
    {E F H : Matrix (Fin a) (Fin a) K} (hE : SimpleProj θ₁ E) (hF : SimpleProj θ₂ F)
    (hH : SimpleProj θ₃ H) (h : IsoSum θ₁ θ₂ E F) (h' : IsoSum θ₂ θ₃ F H) :
    IsoSum θ₁ θ₃ E H := by
  obtain ⟨X, hX, hX0⟩ := h
  obtain ⟨Y, hY, hY0⟩ := h'
  obtain ⟨X', -, hX'X, -⟩ := schur_pair hE hF hX hX0
  obtain ⟨Y', -, hY'Y, -⟩ := schur_pair hF hH hY hY0
  have hXE : X * E = X := by rw [← hX.1, Matrix.mul_assoc, hE.idem]
  have hFX : F * X = X := by rw [← hX.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF.idem]
  have hHY : H * Y = Y := by rw [← hY.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hH.idem]
  refine ⟨Y * X, ⟨?_, fun q => ?_⟩, fun h0 => hE.ne_zero ?_⟩
  · rw [← Matrix.mul_assoc, hHY, Matrix.mul_assoc, hXE]
  · rw [Matrix.mul_assoc, hX.2 q, ← Matrix.mul_assoc, hY.2 q, Matrix.mul_assoc]
  · have : X' * Y' * (Y * X) = E := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y', hY'Y, ← Matrix.mul_assoc, Matrix.mul_assoc X',
        hFX, hX'X]
    rw [← this, h0, Matrix.mul_zero]

/-! ### Twisting -/

/-- Invariance under `θ ∘ τ` for surjective `τ` is invariance under `θ`. -/
theorem invariant_comp_iff (θ : G →* Matrix (Fin a) (Fin a) K) (τ : G →* G)
    (hτ : Function.Surjective τ) (W : Submodule K (Fin a → K)) :
    Invariant (θ.comp τ) W ↔ Invariant θ W :=
  ⟨fun h q => by obtain ⟨r, rfl⟩ := hτ q; exact h r, fun h q => h (τ q)⟩

theorem simpleProj_comp {θ : G →* Matrix (Fin a) (Fin a) K} {E : Matrix (Fin a) (Fin a) K}
    (h : SimpleProj θ E) (τ : G →* G) (hτ : Function.Surjective τ) :
    SimpleProj (θ.comp τ) E := by
  refine ⟨h.idem, fun q => h.comm (τ q), ?_⟩
  obtain ⟨hinv, hne, hmin⟩ := h.simple
  refine ⟨(invariant_comp_iff θ τ hτ _).2 hinv, hne, fun W' hW' hle => ?_⟩
  exact hmin W' ((invariant_comp_iff θ τ hτ _).1 hW') hle

theorem idem_comp {n : ℕ} {θ : G →* Matrix (Fin a) (Fin a) K}
    {e : Fin n → Matrix (Fin a) (Fin a) K} (he : Idem θ e) (τ : G →* G)
    (hτ : Function.Surjective τ) : Idem (θ.comp τ) e := by
  refine ⟨he.mul, he.sum, fun i q => he.comm i (τ q), fun i => ?_⟩
  obtain ⟨hinv, hne, hmin⟩ := he.simple i
  refine ⟨(invariant_comp_iff θ τ hτ _).2 hinv, hne, fun W' hW' hle => ?_⟩
  exact hmin W' ((invariant_comp_iff θ τ hτ _).1 hW') hle

theorem isoSum_comp_iff {θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) K} {E F : Matrix (Fin a) (Fin a) K}
    (τ : G →* G) (hτ : Function.Surjective τ) :
    IsoSum (θ₁.comp τ) (θ₂.comp τ) E F ↔ IsoSum θ₁ θ₂ E F := by
  have hc : ∀ X : Matrix (Fin a) (Fin a) K,
      (∀ q, X * (θ₁.comp τ) q = (θ₂.comp τ) q * X) ↔ ∀ q, X * θ₁ q = θ₂ q * X := fun X =>
    ⟨fun h q => by obtain ⟨r, rfl⟩ := hτ q; exact h r, fun h q => h (τ q)⟩
  constructor
  · rintro ⟨X, hX, h0⟩
    exact ⟨X, ⟨hX.1, (hc X).1 hX.2⟩, h0⟩
  · rintro ⟨X, hX, h0⟩
    exact ⟨X, ⟨hX.1, (hc X).2 hX.2⟩, h0⟩

/-! ### Multiplicities and Krull–Schmidt -/

open Classical in
/-- **Multiplicities are intrinsic** (`group:matching-sums-simple-modules`): isomorphic modules contain each simple
type equally often. -/
theorem card_isoSum_eq {ψ θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) K} {E : Matrix (Fin a) (Fin a) K}
    (hE : SimpleProj ψ E) {n₁ n₂ : ℕ} {e : Fin n₁ → Matrix (Fin a) (Fin a) K}
    {f : Fin n₂ → Matrix (Fin a) (Fin a) K} (he : Idem θ₁ e) (hf : Idem θ₂ f)
    (α : GL (Fin a) K) (hα : ∀ q, α.val * θ₁ q = θ₂ q * α.val) :
    (Finset.univ.filter fun i => IsoSum ψ θ₁ E (e i)).card =
      (Finset.univ.filter fun j => IsoSum ψ θ₂ E (f j)).card := by
  have h1 := finrank_homTo hE he
  have h2 := finrank_homTo hE hf
  have hinv1 : (α⁻¹).val * α.val = 1 := by simp
  have hinv2 : α.val * (α⁻¹).val = 1 := by simp
  have hβ : ∀ q, (α⁻¹).val * θ₂ q = θ₁ q * (α⁻¹).val := fun q => by
    calc (α⁻¹).val * θ₂ q = (α⁻¹).val * θ₂ q * α.val * (α⁻¹).val := by
          simp only [Matrix.mul_assoc, hinv2, Matrix.mul_one]
      _ = (α⁻¹).val * (α.val * θ₁ q) * (α⁻¹).val := by
          rw [Matrix.mul_assoc ((α⁻¹).val) (θ₂ q) α.val, ← hα q]
      _ = θ₁ q * (α⁻¹).val := by rw [← Matrix.mul_assoc, hinv1, Matrix.one_mul]
  let L : HomTo ψ θ₁ E ≃ₗ[K] HomTo ψ θ₂ E :=
    { toFun := fun X => ⟨α.val * X.val, by
        refine ⟨by rw [Matrix.mul_assoc, X.2.1], fun q => ?_⟩
        rw [Matrix.mul_assoc, X.2.2 q, ← Matrix.mul_assoc, hα q, Matrix.mul_assoc]⟩
      invFun := fun X => ⟨(α⁻¹).val * X.val, by
        refine ⟨by rw [Matrix.mul_assoc, X.2.1], fun q => ?_⟩
        rw [Matrix.mul_assoc, X.2.2 q, ← Matrix.mul_assoc, hβ q, Matrix.mul_assoc]⟩
      map_add' := fun X Y => Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun c X => Subtype.ext (Matrix.mul_smul _ _ _)
      left_inv := fun X => Subtype.ext (by
        show (α⁻¹).val * (α.val * X.val) = X.val
        rw [← Matrix.mul_assoc, hinv1, Matrix.one_mul])
      right_inv := fun X => Subtype.ext (by
        show α.val * ((α⁻¹).val * X.val) = X.val
        rw [← Matrix.mul_assoc, hinv2, Matrix.one_mul]) }
  have heq := L.finrank_eq
  rw [h1, h2] at heq
  have hpos : 0 < finrank K (HomP ψ ψ E E) := by
    refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨E, ⟨by rw [hE.idem, hE.idem], hE.comm⟩⟩,
      fun h => hE.ne_zero (Subtype.ext_iff.1 h)⟩
  exact Nat.eq_of_mul_eq_mul_right hpos heq

open Classical in
/-- **Krull–Schmidt for sums of simple modules** (`group:matching-sums-simple-modules`). If each summand type of the
first module occurs among the summands of the second at least as often as among those of the
first, the modules are isomorphic. -/
theorem exists_iso_of_card_le {θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) K} {n₁ n₂ : ℕ}
    {e : Fin n₁ → Matrix (Fin a) (Fin a) K} {f : Fin n₂ → Matrix (Fin a) (Fin a) K}
    (he : Idem θ₁ e) (hf : Idem θ₂ f)
    (h : ∀ i, (Finset.univ.filter fun l => IsoSum θ₁ θ₁ (e i) (e l)).card ≤
      (Finset.univ.filter fun j => IsoSum θ₁ θ₂ (e i) (f j)).card) :
    ∃ α : GL (Fin a) K, ∀ q, α.val * θ₁ q = θ₂ q * α.val := by
  have hsE := he.simpleProj
  have hsF := hf.simpleProj
  let N : Fin n₁ → Finset (Fin n₂) := fun i => Finset.univ.filter fun j => IsoSum θ₁ θ₂ (e i) (f j)
  let C : Fin n₁ → Fin n₁ → Prop := fun i l => IsoSum θ₁ θ₁ (e i) (e l)
  have hNeq : ∀ i l, C i l → N l = N i := fun i l hil => by
    ext j
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => isoSum_trans3 (hsE i) (hsE l) (hsF j) hil h,
      fun h => isoSum_trans3 (hsE l) (hsE i) (hsF j) (isoSum_symm (hsE i) (hsE l) hil) h⟩
  have hNdisj : ∀ i l, ¬ C i l → Disjoint (N i) (N l) := fun i l hil => by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    exact hil (isoSum_trans3 (hsE i) (hsF j) (hsE l) hj (isoSum_symm (hsE l) (hsF j) hj'))
  have hall : ∀ s : Finset (Fin n₁), s.card ≤ (s.biUnion N).card := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      let c := s.filter fun l => C i l
      let s' := s.filter fun l => ¬ C i l
      have hii : C i i := isoSum_refl (hsE i)
      have hss : s' ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
        have : i ∈ s' := h ▸ hi
        exact (Finset.mem_filter.1 this).2 hii
      have ih' := ih s' hss
      have hcs : c.card + s'.card = s.card := Finset.card_filter_add_card_filter_not _
      have hc : c.card ≤ (N i).card := by
        refine le_trans (Finset.card_le_card ?_) (h i)
        intro l hl
        simp only [c, Finset.mem_filter] at hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hl.2
      have hdisj : Disjoint (N i) (s'.biUnion N) := by
        rw [Finset.disjoint_biUnion_right]
        intro l hl
        exact hNdisj i l (Finset.mem_filter.1 hl).2
      have hsub : N i ∪ s'.biUnion N ⊆ s.biUnion N := by
        refine Finset.union_subset (Finset.subset_biUnion_of_mem N hi) ?_
        exact Finset.biUnion_subset_biUnion_of_subset_left N (Finset.filter_subset _ _)
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at this
      omega
  obtain ⟨π, hπ, hπN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).1 hall
  have hiso : ∀ i, IsoSum θ₁ θ₂ (e i) (f (π i)) := fun i => by
    have := hπN i
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  choose X hX hX0 using hiso
  obtain ⟨hU, hc⟩ := iso_of_matching he hf π hπ X hX hX0
  exact ⟨hU.unit, fun q => by rw [IsUnit.unit_spec]; exact hc q⟩

/-- A decomposition of `K^a` into nonzero summands has at most `a` summands. -/
theorem Idem.card_le {n : ℕ} {θ : G →* Matrix (Fin a) (Fin a) K}
    {e : Fin n → Matrix (Fin a) (Fin a) K} (he : Idem θ e) : n ≤ a := by
  have hex : ∀ i, ∃ v : Fin a → K, e i *ᵥ v ≠ 0 := fun i => by
    by_contra hcon
    refine he.ne_zero i (matrix_eq_of_mulVec fun v => ?_)
    by_contra hv
    exact hcon ⟨v, by rwa [Matrix.zero_mulVec] at hv⟩
  choose v hv using hex
  let w : Fin n → (Fin a → K) := fun i => e i *ᵥ v i
  have hli : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := congrArg (fun x => e j *ᵥ x) hg
    simp only [Matrix.mulVec_zero] at h1
    rw [Matrix.mulVec_sum, Finset.sum_eq_single j] at h1
    · simp only [w, Matrix.mulVec_smul, Matrix.mulVec_mulVec, he.idem] at h1
      exact (smul_eq_zero.1 h1).resolve_right (hv j)
    · intro i _ hij
      simp only [w, Matrix.mulVec_smul, Matrix.mulVec_mulVec, he.orth (Ne.symm hij),
        Matrix.zero_mulVec, smul_zero]
    · simp
  have := hli.fintype_card_le_finrank
  simpa using this

end GroupIso.GroupIsoSec.ModAlg2
