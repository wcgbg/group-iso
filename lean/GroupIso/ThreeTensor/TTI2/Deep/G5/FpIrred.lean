import GroupIso.MatrixGroup.LC.CoordsMath
import GroupIso.Deg2.R2b.IndexIrred

/-!
# The natural module of a large classical group is irreducible over the prime field

For `tensor:balanced-subspace`, Step G5 of `tensor:algorithm`: the orbit
bound uses that the standard module `X` of a large classical local component is a simple
`F_p`-module ("The natural modules are absolutely irreducible", `thm:large-component`). The project has
the irreducibility over the defining field `K` (`GroupIso.Deg2.R2bIndex.classical_natural_irreducible`) and the
commutant over `F_p` (`W3Coords.classical_fp_centralizer`, `matrix:local-structural-input-its-construction`); this file derives
the irreducibility over `F_p`.

* `fp_irreducible`: for a classical group `T ≤ GL(a, K)` in natural coordinates with `a ≥ 68`,
  every `T`-invariant `F_p`-subspace of `K^a` is `0` or `K^a`.

Proof. Let `W₀` be a minimal nonzero invariant subspace. The sum of the `c W₀`, `c ∈ K`, is a
nonzero invariant `K`-subspace, hence `K^a`. Choose an invariant `M'` maximal with `M' ∩ W₀ = 0`.
If `M' + W₀ ≠ K^a`, some `c W₀` is not contained in it, meets it trivially (it is simple), and
`M' + c W₀` contradicts the maximality of `M'`. So `K^a = M' ⊕ W₀`, and the projection onto `W₀`
commutes with `T`; it is a scalar, equal to `1` on `W₀`, so `M' = 0` and `W₀ = K^a`.
-/

namespace GroupIso.W7Deep

open Matrix Module GroupIso.MatrixGroup

section FpIrred

variable {p : ℕ} {K : Type} [Field K] [Algebra (ZMod p) K] {a : ℕ}
  {T : Subgroup (GL (Fin a) K)}

/-- `W` is invariant under `T`. -/
def InvT (T : Subgroup (GL (Fin a) K)) (W : Submodule (ZMod p) (Fin a → K)) : Prop :=
  ∀ g ∈ T, ∀ v ∈ W, (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ W

/-- Multiplication by a scalar of `K`, as an `F_p`-linear map. -/
def smulL (c : K) : (Fin a → K) →ₗ[ZMod p] (Fin a → K) where
  toFun v := c • v
  map_add' v w := smul_add c v w
  map_smul' r v := by
    simp only [RingHom.id_apply]
    rw [smul_comm]

theorem smulL_apply (c : K) (v : Fin a → K) : (smulL (p := p) c) v = c • v := rfl

theorem invT_map_smul {W : Submodule (ZMod p) (Fin a → K)} (hW : InvT T W) (c : K) :
    InvT T (W.map (smulL c)) := by
  rintro g hg _ ⟨w, hw, rfl⟩
  exact ⟨_, hW g hg w hw, by rw [smulL_apply, smulL_apply, mulVec_smul]⟩

theorem invT_sup {W W' : Submodule (ZMod p) (Fin a → K)} (hW : InvT T W) (hW' : InvT T W') :
    InvT T (W ⊔ W') := by
  intro g hg v hv
  obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.1 hv
  rw [mulVec_add]
  exact Submodule.add_mem_sup (hW g hg w hw) (hW' g hg w' hw')

theorem invT_inf {W W' : Submodule (ZMod p) (Fin a → K)} (hW : InvT T W) (hW' : InvT T W') :
    InvT T (W ⊓ W') := fun g hg v hv => ⟨hW g hg v hv.1, hW' g hg v hv.2⟩

theorem smulL_inv_comp {c : K} (hc : c ≠ 0) :
    (smulL (p := p) (a := a) c⁻¹).comp (smulL c) = LinearMap.id :=
  LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, smulL_apply, smulL_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rfl

theorem smulL_comp_inv {c : K} (hc : c ≠ 0) :
    (smulL (p := p) (a := a) c).comp (smulL c⁻¹) = LinearMap.id :=
  LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, smulL_apply, smulL_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rfl

theorem map_smul_inv {W : Submodule (ZMod p) (Fin a → K)} {c : K} (hc : c ≠ 0) :
    (W.map (smulL c)).map (smulL (p := p) c⁻¹) = W := by
  rw [← Submodule.map_comp, smulL_inv_comp hc, Submodule.map_id]

/-- **The natural module of a large classical group is irreducible over `F_p`.** -/
theorem fp_irreducible [Fact p.Prime] [Fintype K] (ha : 68 ≤ a) (hT : IsClassicalMatrixGroup 0 0 T)
    (W : Submodule (ZMod p) (Fin a → K)) (hW : InvT T W) : W = ⊥ ∨ W = ⊤ := by
  classical
  have hT' : IsClassicalMatrixGroup 64 32 T :=
    W3Coords.classical_witt (p := p) (by omega) (⟨by omega, hT.2⟩ : IsClassicalMatrixGroup 64 0 T)
  by_cases hWb : W = ⊥
  · exact Or.inl hWb
  right
  have hfin : Finite (Submodule (ZMod p) (Fin a → K)) := inferInstance
  -- a minimal nonzero invariant subspace `W₀ ≤ W`
  obtain ⟨W₀, ⟨hW₀inv, hW₀ne, hW₀le⟩, hmin⟩ :=
    (wellFounded_lt (α := Submodule (ZMod p) (Fin a → K))).has_min
      {U | InvT T U ∧ U ≠ ⊥ ∧ U ≤ W} ⟨W, hW, hWb, le_rfl⟩
  have hsimple : ∀ U, InvT T U → U ≤ W₀ → U = ⊥ ∨ U = W₀ := by
    intro U hU hUle
    by_cases hUb : U = ⊥
    · exact Or.inl hUb
    · right
      by_contra hne
      exact hmin U ⟨hU, hUb, hUle.trans hW₀le⟩ (lt_of_le_of_ne hUle hne)
  -- the sum of the `c W₀` is everything
  let Q : Submodule (ZMod p) (Fin a → K) := ⨆ c : K, W₀.map (smulL c)
  have hQsmul : ∀ (c : K) v, v ∈ Q → c • v ∈ Q := by
    intro c v hv
    refine Submodule.iSup_induction _ (motive := fun v => c • v ∈ Q) hv (fun c' v hv => ?_)
      (by rw [smul_zero]; exact Q.zero_mem) (fun v v' ih ih' => by rw [smul_add]; exact Q.add_mem ih ih')
    obtain ⟨w, hw, rfl⟩ := hv
    have : c • (smulL (p := p) c') w = (smulL (p := p) (c * c')) w := by
      simp [smulL_apply, smul_smul]
    rw [this]
    exact Submodule.mem_iSup_of_mem (c * c') ⟨w, hw, rfl⟩
  let QK : Submodule K (Fin a → K) :=
    { carrier := Q
      add_mem' := Q.add_mem
      zero_mem' := Q.zero_mem
      smul_mem' := hQsmul }
  have hQinv : InvT T Q := by
    intro g hg v hv
    refine Submodule.iSup_induction _
      (motive := fun v => (g : Matrix (Fin a) (Fin a) K) *ᵥ v ∈ Q) hv
      (fun c v hv => Submodule.mem_iSup_of_mem c (invT_map_smul hW₀inv c g hg v hv))
      (by rw [mulVec_zero]; exact Q.zero_mem)
      (fun v v' ih ih' => by rw [mulVec_add]; exact Q.add_mem ih ih')
  have hQtop : Q = ⊤ := by
    rcases GroupIso.Deg2.R2bIndex.classical_natural_irreducible hT' QK (fun g hg v hv => hQinv g hg v hv) with
      h | h
    · exfalso
      apply hW₀ne
      rw [eq_bot_iff]
      intro w hw
      have hwQ : w ∈ QK := by
        have : (smulL (p := p) (1 : K)) w = w := by simp [smulL_apply]
        exact this ▸ Submodule.mem_iSup_of_mem (1 : K) ⟨w, hw, rfl⟩
      rw [h, Submodule.mem_bot] at hwQ
      rw [hwQ]; exact Submodule.zero_mem _
    · rw [eq_top_iff]
      intro v _
      have : v ∈ QK := h ▸ Submodule.mem_top
      exact this
  -- an invariant `M'` maximal with `M' ⊓ W₀ = ⊥`
  obtain ⟨M', ⟨hM'inv, hM'W⟩, hmax⟩ :=
    (wellFounded_gt (α := Submodule (ZMod p) (Fin a → K))).has_min
      {U | InvT T U ∧ U ⊓ W₀ = ⊥} ⟨⊥, fun _ _ v hv => by
        rw [Submodule.mem_bot] at hv ⊢; rw [hv, mulVec_zero], bot_inf_eq _⟩
  have hsup : M' ⊔ W₀ = ⊤ := by
    by_contra hP
    set P := M' ⊔ W₀
    have hex : ∃ c : K, ¬ W₀.map (smulL c) ≤ P := by
      by_contra h
      push Not at h
      exact hP (eq_top_iff.2 (hQtop ▸ iSup_le h))
    obtain ⟨c, hc⟩ := hex
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hc
      rintro _ ⟨w, -, rfl⟩
      rw [smulL_apply, zero_smul]; exact P.zero_mem
    set W₁ := W₀.map (smulL (p := p) c)
    have hW₁inv : InvT T W₁ := invT_map_smul hW₀inv c
    have hW₁P : W₁ ⊓ P = ⊥ := by
      have hinv : InvT T ((W₁ ⊓ P).map (smulL c⁻¹)) :=
        invT_map_smul (invT_inf hW₁inv (invT_sup hM'inv hW₀inv)) c⁻¹
      have hle : (W₁ ⊓ P).map (smulL c⁻¹) ≤ W₀ := by
        calc (W₁ ⊓ P).map (smulL c⁻¹) ≤ W₁.map (smulL c⁻¹) := Submodule.map_mono inf_le_left
          _ = W₀ := map_smul_inv hc0
      rcases hsimple _ hinv hle with h | h
      · have := congrArg (Submodule.map (smulL (p := p) c)) h
        rw [Submodule.map_bot, ← Submodule.map_comp] at this
        rwa [smulL_comp_inv hc0, Submodule.map_id] at this
      · exfalso
        apply hc
        have := congrArg (Submodule.map (smulL (p := p) c)) h
        rw [← Submodule.map_comp] at this
        rw [smulL_comp_inv hc0, Submodule.map_id] at this
        exact inf_eq_left.1 this
    have hW₁ne : W₁ ≠ ⊥ := by
      intro h
      apply hW₀ne
      rw [← map_smul_inv (W := W₀) hc0]
      show W₁.map _ = ⊥
      rw [h, Submodule.map_bot]
    -- `M' ⊔ W₁` is larger and still meets `W₀` trivially
    have hnew : (M' ⊔ W₁) ⊓ W₀ = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      obtain ⟨hv1, hv2⟩ := hv
      obtain ⟨m', hm', w₁, hw₁, rfl⟩ := Submodule.mem_sup.1 hv1
      have hw₁P : w₁ ∈ P := by
        have h1 : m' + w₁ ∈ P := Submodule.mem_sup_right hv2
        have h2 : m' ∈ P := Submodule.mem_sup_left hm'
        have := P.sub_mem h1 h2
        rwa [add_sub_cancel_left] at this
      have hw₁0 : w₁ = 0 := by
        have : w₁ ∈ W₁ ⊓ P := ⟨hw₁, hw₁P⟩
        rw [hW₁P, Submodule.mem_bot] at this
        exact this
      subst hw₁0
      rw [add_zero] at hv2 ⊢
      have : m' ∈ M' ⊓ W₀ := ⟨hm', hv2⟩
      rw [hM'W] at this
      exact this
    have hlt : M' < M' ⊔ W₁ := by
      refine lt_of_le_of_ne le_sup_left fun h => hW₁ne ?_
      have hle : W₁ ≤ M' := h ▸ le_sup_right
      rw [eq_bot_iff]
      intro v hv
      have : v ∈ W₁ ⊓ P := ⟨hv, Submodule.mem_sup_left (hle hv)⟩
      rwa [hW₁P] at this
    exact hmax _ ⟨invT_sup hM'inv hW₁inv, hnew⟩ hlt
  -- the projection onto `W₀` along `M'` is a scalar
  have hcompl : IsCompl W₀ M' := ⟨by rw [disjoint_iff, inf_comm, hM'W],
    by rw [codisjoint_iff, sup_comm, hsup]⟩
  let φ : (Fin a → K) →ₗ[ZMod p] (Fin a → K) := W₀.subtype ∘ₗ Submodule.projectionOnto W₀ M' hcompl
  have hφW : ∀ w ∈ W₀, φ w = w := fun w hw => by
    have := Submodule.projectionOnto_apply_left hcompl ⟨w, hw⟩
    simp only [φ, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [this]
  have hφM : ∀ m ∈ M', φ m = 0 := fun m hm => by
    have := Submodule.projectionOnto_apply_right hcompl ⟨m, hm⟩
    simp only [φ, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [this]; rfl
  have hφT : ∀ g ∈ T, ∀ v, φ ((g : Matrix (Fin a) (Fin a) K) *ᵥ v) =
      (g : Matrix (Fin a) (Fin a) K) *ᵥ φ v := by
    intro g hg v
    have hv : v ∈ W₀ ⊔ M' := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨w, hw, m, hm, rfl⟩ := Submodule.mem_sup.1 hv
    rw [mulVec_add, map_add, map_add, hφW _ (hW₀inv g hg w hw), hφM _ (hM'inv g hg m hm),
      hφW w hw, hφM m hm, add_zero, add_zero]
  obtain ⟨c, hc⟩ := W3Coords.classical_fp_centralizer ha hT φ hφT
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₀ne
  have hc1 : c = 1 := by
    have h := hc w
    rw [hφW w hw] at h
    have h' : (c - 1) • w = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact sub_eq_zero.1 h''
    · exact absurd h'' hw0
  have hM'b : M' = ⊥ := by
    rw [eq_bot_iff]
    intro m hm
    have h := hc m
    rw [hφM m hm, hc1, one_smul] at h
    rw [Submodule.mem_bot]; exact h.symm
  have hW₀top : W₀ = ⊤ := by
    rw [← hsup, hM'b, bot_sup_eq]
  exact eq_top_iff.2 (hW₀top ▸ hW₀le)

end FpIrred

end GroupIso.W7Deep
