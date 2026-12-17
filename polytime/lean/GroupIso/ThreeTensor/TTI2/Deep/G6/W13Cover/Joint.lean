import GroupIso.ThreeTensor.TTI2.Deep.G6.Joint
import GroupIso.ThreeTensor.TTI2.Deep.G6.W13Cover.Local
import GroupIso.ThreeTensor.TTI2.Deep.G6.W13Cover.Abstract

/-!
# The arguments as blocks of the joint action

Supporting lemmas for `GroupIso.W11Deep.g6_cover` (`tensor:pairing-map-its-parameters`). The argument `V_k`
sits in `V_0 ⊕ V_1 ⊕ V_2` as the coordinates `[o_k, o_k + d_k)` (`R2bStruct.embed`, `o_k =
W9Deep.offJ`):

* `jMatZ_mulVec_embed`, `rhoJ_embed`: the joint action of `h ∈ H` preserves the image `U_k` of
  `V_k` and acts on it as `ρ_k(h)`;
* `psiJ`: the action of the joint matrix group on `V_k` (well defined because the joint action
  determines the action on each argument, `W10Deep.rhoJ_blocks`);
* `U_inv`, `U_irr`: `U_k` is invariant and irreducible under the joint matrix group when `V_k` is
  irreducible;
* `glin_map_eq`, `centralQuotCard_le_card`, `exists_not_mem_of_centralQuotCard`: small facts.

Not a numbered environment; all proved.
-/

namespace GroupIso.W13Cover

open Matrix Module
open GroupIso.GroupIsoSec.CohomAlg (mv mv_fin mv_blockSum mv_kron)
open GroupIso.MatrixGroup (GLin Vec IsInvariant centralQuotCard)
open GroupIso.W9Deep GroupIso.W10Deep
open GroupIso.Deg2.R4b (sumShape)

variable {K : Type*} [CommRing K]

theorem mv_jMatZ_col (I : QTMTInst) (N : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) K) {k : ℕ}
    (hk : k < 3) {b : ℕ} (hb : b < I.d k) (r : ℕ) :
    mv (jMatZ I N) r (offJ I k + b) =
      if offJ I k ≤ r ∧ r < offJ I k + I.d k then mv (N k) (r - offJ I k) b else 0 := by
  rw [mv_jMatZ]
  have e : sumShape 3 = [[⟨0, false, 0⟩], [⟨1, false, 0⟩], [⟨2, false, 0⟩]] := rfl
  rw [e]
  show mv (blockSum (compMat I.field.p I.d N [⟨0, false, 0⟩])
    (blockSum (compMat I.field.p I.d N [⟨1, false, 0⟩])
      (blockSum (compMat I.field.p I.d N [⟨2, false, 0⟩]) (1 : Matrix (Fin 0) (Fin 0) K)))) _ _ = _
  have c : ∀ i, compDim I.d [⟨i, false, 0⟩] = I.d i := fun i => by simp [compDim]
  have z : ∀ i j, mv (1 : Matrix (Fin 0) (Fin 0) K) i j = 0 := fun i j =>
    GroupIso.GroupIsoSec.CohomAlg.mv_of_le_left _ _ (Nat.zero_le _)
  interval_cases k <;>
    simp only [offJ, List.getD_cons_zero, List.getD_cons_succ, zero_add, mv_blockSum, c,
      mv_compMat_single, z] at hb ⊢ <;>
    split_ifs <;> first | rfl | omega | (congr 1 <;> omega)


open GroupIso.Deg2.R2bStruct (embed embed_apply)

theorem sum_embed {p D o n : ℕ} (h : o + n ≤ D) (g : Fin D → ZMod p → ZMod p)
    (hg : ∀ c, g c 0 = 0) (v : Fin n → ZMod p) :
    ∑ c : Fin D, g c (embed (p := p) D o n v c) = ∑ b : Fin n, g ⟨o + b, by omega⟩ (v b) := by
  classical
  let e : Fin n ↪ Fin D := ⟨fun b => ⟨o + b, by omega⟩, fun a b hab => by
    simp only [Fin.mk.injEq] at hab; exact Fin.ext (by omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    have hb : ((e b : Fin D) : ℕ) = o + b := rfl
    rw [embed_apply, dite_eq_left (by rw [hb]; omega)]
    congr 1; ext; simp only [hb]; omega
  · intro c _ hc
    rw [embed_apply, dite_eq_right, hg]
    rintro ⟨h1, h2⟩
    apply hc
    refine Finset.mem_map.2 ⟨⟨c - o, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    show o + (c - o) = c
    omega

theorem jMatZ_mulVec_embed (I : QTMTInst) {p : ℕ}
    (N : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)) {k : ℕ} (hk : k < 3)
    (v : Fin (I.d k) → ZMod p) :
    jMatZ I N *ᵥ embed (jDim I) (offJ I k) (I.d k) v =
      embed (jDim I) (offJ I k) (I.d k) (N k *ᵥ v) := by
  have hle := offJ_add_le I hk
  funext r
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_embed hle (fun c x => jMatZ I N r c * x) (fun c => mul_zero _)]
  have hcol : ∀ b : Fin (I.d k), jMatZ I N r ⟨offJ I k + b, by omega⟩ =
      if h : offJ I k ≤ r ∧ (r : ℕ) < offJ I k + I.d k then N k ⟨r - offJ I k, by omega⟩ b
      else 0 := by
    intro b
    have := mv_jMatZ_col I N hk b.2 r
    have key : jMatZ I N r ⟨offJ I k + b, by omega⟩ = mv (jMatZ I N) r (offJ I k + b) :=
      (mv_fin (jMatZ I N) r ⟨offJ I k + b, by omega⟩).symm
    rw [key, this]
    split_ifs with h
    · exact mv_fin (N k) ⟨r - offJ I k, by omega⟩ b
    · rfl
  simp_rw [hcol]
  rw [embed_apply]
  split_ifs with h
  · simp [Matrix.mulVec, dotProduct]
  · simp


/-! ### The joint action on an argument -/

section Act

variable {I : QTMTInst} [Fact I.field.p.Prime]
  (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))

/-- The image `U_k` of `V_k` in `V_0 ⊕ V_1 ⊕ V_2`. -/
noncomputable abbrev ιK (I : QTMTInst) (k : ℕ) :
    (Fin (I.d k) → ZMod I.field.p) →ₗ[ZMod I.field.p] Vec I.field.p (jDim I) :=
  embed (jDim I) (offJ I k) (I.d k)

omit [Fact I.field.p.Prime] in
theorem ιK_injective {k : ℕ} (hk : k < 3) : Function.Injective (ιK I k) :=
  GroupIso.Deg2.R2bStruct.embed_injective (offJ_add_le I hk)

theorem rhoJ_embed (h : I.H) {k : ℕ} (hk : k < 3) (v : Fin (I.d k) → ZMod I.field.p) :
    ((rhoJ ρ h : GLin (ZMod I.field.p) (Vec I.field.p (jDim I))) :
      Vec I.field.p (jDim I) →ₗ[ZMod I.field.p] Vec I.field.p (jDim I)) (ιK I k v) =
      ιK I k (ρ k h *ᵥ v) := by
  rw [rhoJ_apply, Matrix.toLin'_apply]
  exact jMatZ_mulVec_embed I (fun i => ρ i h) hk v

theorem rhoU_congr {k : ℕ} {a b : I.H} (e : ρ k a = ρ k b) :
    GroupIso.W5Deep.rhoU ρ k a = GroupIso.W5Deep.rhoU ρ k b := by
  apply Units.ext
  rw [GroupIso.W5Deep.rhoU_apply, GroupIso.W5Deep.rhoU_apply, e]

variable (hex : ∀ g ∈ GJ I, ∃ h, rhoJ ρ h = g)

/-- A preimage in `H` of an element of the joint matrix group. -/
noncomputable def hOf (g : GJ I) : I.H := Classical.choose (hex g g.2)

theorem rhoJ_hOf (g : GJ I) : rhoJ ρ (hOf ρ hex g) = g := Classical.choose_spec (hex g g.2)

/-- **The action of the joint matrix group on the argument `V_k`.** -/
noncomputable def psiJ {k : ℕ} (hk : k < 3) :
    GJ I →* GLin (ZMod I.field.p) (Fin (I.d k) → ZMod I.field.p) where
  toFun g := GroupIso.W5Deep.rhoU ρ k (hOf ρ hex g)
  map_one' := by
    rw [← map_one (GroupIso.W5Deep.rhoU ρ k)]
    refine rhoU_congr ρ (rhoJ_blocks ρ ?_ hk)
    rw [rhoJ_hOf, map_one]; rfl
  map_mul' g g' := by
    rw [← map_mul]
    refine rhoU_congr ρ (rhoJ_blocks ρ ?_ hk)
    rw [rhoJ_hOf, map_mul, rhoJ_hOf, rhoJ_hOf]; rfl

theorem psiJ_eq {k : ℕ} (hk : k < 3) {g : GJ I} {h : I.H} (e : rhoJ ρ h = g) :
    psiJ ρ hex hk g = GroupIso.W5Deep.rhoU ρ k h :=
  rhoU_congr ρ (rhoJ_blocks ρ ((rhoJ_hOf ρ hex g).trans e.symm) hk)

theorem psiJ_embed {k : ℕ} (hk : k < 3) (g : GJ I) (v : Fin (I.d k) → ZMod I.field.p) :
    (((g : GJ I) : GLin (ZMod I.field.p) (Vec I.field.p (jDim I))) :
      Vec I.field.p (jDim I) →ₗ[ZMod I.field.p] Vec I.field.p (jDim I)) (ιK I k v) =
      ιK I k (((psiJ ρ hex hk g : GLin (ZMod I.field.p) (Fin (I.d k) → ZMod I.field.p)) :
        (Fin (I.d k) → ZMod I.field.p) →ₗ[ZMod I.field.p] _) v) := by
  rw [← rhoJ_hOf ρ hex g, rhoJ_embed ρ _ hk, psiJ_eq ρ hex hk (rhoJ_hOf ρ hex g),
    GroupIso.W5Deep.rhoU_apply, Matrix.toLin'_apply]

include hex in
/-- `U_k` is invariant under the joint matrix group. -/
theorem U_inv {k : ℕ} (hk : k < 3) : IsInvariant (GJ I) (LinearMap.range (ιK I k)) := by
  rintro g hg _ ⟨v, rfl⟩
  rw [show g = ((⟨g, hg⟩ : GJ I) : GLin _ _) from rfl, psiJ_embed ρ hex hk]
  exact LinearMap.mem_range_self _ _

/-- `U_k` is irreducible under the joint matrix group when `V_k` is irreducible. -/
theorem U_irr (hmem : ∀ h, rhoJ ρ h ∈ GJ I) {k : ℕ} (hk : k < 3)
    (hirr : ∀ W : Submodule (ZMod I.field.p) (Fin (I.d k) → ZMod I.field.p),
      (∀ h : I.H, W.map (Matrix.toLin' (ρ k h)) ≤ W) → W = ⊥ ∨ W = ⊤)
    (W : Submodule (ZMod I.field.p) (Vec I.field.p (jDim I))) (hWU : W ≤ LinearMap.range (ιK I k))
    (hW : IsInvariant (GJ I) W) : W = ⊥ ∨ W = LinearMap.range (ιK I k) := by
  have hinj := ιK_injective (I := I) hk
  rcases hirr (W.comap (ιK I k)) (fun h => by
      rintro _ ⟨v, hv, rfl⟩
      show ιK I k (Matrix.toLin' (ρ k h) v) ∈ W
      rw [Matrix.toLin'_apply, ← rhoJ_embed ρ h hk]
      exact hW _ (hmem h) _ hv) with h | h
  · left
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨v, rfl⟩ := hWU hx
    have : v ∈ W.comap (ιK I k) := hx
    rw [h, Submodule.mem_bot] at this
    rw [this, map_zero]; exact Submodule.zero_mem _
  · right
    refine le_antisymm hWU ?_
    rintro _ ⟨v, rfl⟩
    have : v ∈ W.comap (ιK I k) := h ▸ Submodule.mem_top
    exact this

end Act

/-! ### Small facts -/

/-- An invertible map preserving `W` maps `W` onto itself. -/
theorem glin_map_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (g : GLin K V) {W : Submodule K V} (h : ∀ w ∈ W, (g : V →ₗ[K] V) w ∈ W) :
    W.map (g : V →ₗ[K] V) = W :=
  GroupIso.Deg2.R2bStruct.map_equiv_eq (LinearMap.GeneralLinearGroup.toLinearEquiv g)
    (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)

theorem centralQuotCard_le_card {G : Type*} [Group G] {A K : Subgroup G} [Finite A] :
    centralQuotCard A K ≤ Nat.card A := by
  classical
  unfold centralQuotCard
  split_ifs with hN
  · exact (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)).trans
      (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _))
  · exact Nat.zero_le _

theorem exists_not_mem_of_centralQuotCard {G : Type*} [Group G] {A K : Subgroup G}
    (h : 1 < centralQuotCard A K) : ∃ q ∈ A, q ∉ K := by
  classical
  by_contra hno
  push Not at hno
  unfold centralQuotCard at h
  split_ifs at h with hN
  · have hsub : Subsingleton (A ⧸ K.subgroupOf A) := by
      refine ⟨fun a b => ?_⟩
      induction a using QuotientGroup.induction_on with
      | H a =>
        induction b using QuotientGroup.induction_on with
        | H b =>
          rw [QuotientGroup.eq]
          exact Subgroup.mem_subgroupOf.2 (hno _ (a⁻¹ * b).2)
    have : Nat.card ((A ⧸ K.subgroupOf A) ⧸ Subgroup.center (A ⧸ K.subgroupOf A)) ≤ 1 :=
      (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)).trans
        (by let _ : Unique (A ⧸ K.subgroupOf A) := uniqueOfSubsingleton 1; rw [Nat.card_unique])
    omega
  · omega

end GroupIso.W13Cover
