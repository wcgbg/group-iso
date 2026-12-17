import GroupIso.Deg2.R2.ConvLayerAlg
import Mathlib.Algebra.DirectSum.Module

/-!
# The conversion: correctness of the layer computation

`rewrite:step-evaluate` (steps R2(a)–(b) of `rewrite:common-algorithm`) and `transport:separate-actions-current-factors` (Appendix
`rewrite:conversion`). Correctness of `layCore` (`Deg2/R2/ConvLayerAlg.lean`): for an irreducible
invariant block `U` (the coordinates `[off, off + e)` of `F_p^d`) of a group `H` with an invariant
composition flag whose layers are decomposed into blocks (`FlagOut.Spec`),

* `layJ` is the least `j` with `U ≤ V_{j+1}`, and `U ∩ V_j = 0`, `V_j ⊕ U = V_{j+1}`;
* the columns of `T` are bases of the projections `U ∩ B` of the blocks `B` of the layer, block
  after block, so `T` is invertible and `V_j + T(block α) = B_α`.

Everything here is proved.
-/

namespace GroupIso.W4Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Matrix GroupIso.Deg2.Alg2
  GroupIso.Deg2.R2bStruct

variable {p : ℕ} [hp : Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v

/-! ### Unit vectors and the block `U` -/

theorem embed_single {d off e : ℕ} (h : off + e ≤ d) (t : Fin e) :
    embed (p := p) d off e (Pi.single t 1) = Pi.single ⟨off + t, by omega⟩ 1 := by
  funext k
  rw [embed_apply]
  split_ifs with h1
  · have e1 : ((k : ℕ) - off = t) ↔ ((k : ℕ) = off + t) := by omega
    simp only [Pi.single_apply, Fin.ext_iff, e1]
  · rw [Pi.single_apply, ite_eq_right_iff.2 (fun h' => absurd (by rw [h']; simp) h1)]

theorem decVec_unitV_off {d off e : ℕ} (h : off + e ≤ d) (t : Fin e) :
    (V[d] (FpA.unitV d (off + t))) = embed (p := p) d off e (Pi.single t 1) := by
  rw [embed_single h, FpA.decVec_unitV]

theorem range_embed_le {d off e : ℕ} (W : Submodule (ZMod p) (Fin d → ZMod p))
    (hW : ∀ t : Fin e, embed (p := p) d off e (Pi.single t 1) ∈ W) :
    LinearMap.range (embed (p := p) d off e) ≤ W := by
  rintro _ ⟨v, rfl⟩
  rw [← Finset.univ_sum_single v, map_sum]
  refine W.sum_mem fun t _ => ?_
  rw [show (Pi.single t (v t) : Fin e → ZMod p) = v t • Pi.single t 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]
  exact W.smul_mem _ (hW t)

/-- **The test `inFlagB`**: `U ≤ span(vs)`. -/
theorem inFlagB_iff {d off e : ℕ} (h : off + e ≤ d) (vs : List FVec) :
    inFlagB p d off e vs = true ↔
      LinearMap.range (embed (p := p) d off e) ≤ spanVecs (decFp p) d vs := by
  unfold inFlagB
  rw [List.all_eq_true]
  constructor
  · intro hall
    refine range_embed_le _ fun t => ?_
    have := hall t (List.mem_range.2 t.2)
    rw [FpLA.memSpan_iff, decVec_unitV_off h] at this
    exact this
  · intro hle t ht
    rw [FpLA.memSpan_iff, decVec_unitV_off h ⟨t, List.mem_range.1 ht⟩]
    exact hle (LinearMap.mem_range_self _ _)

/-! ### The linear system -/

theorem sysMat_mulVec {d off e : ℕ} (vs : List FVec) (x : Fin (vs.length + e) → ZMod p) :
    decMat (decFp p) d (vs.length + e) (sysMat d off e vs) *ᵥ x =
      (∑ k : Fin vs.length, x (Fin.castAdd e k) • (V[d] vs[k])) +
        embed (p := p) d off e (fun t => x (Fin.natAdd vs.length t)) := by
  funext r
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Pi.add_apply, Finset.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [decMat, sysMat, Pi.smul_apply, smul_eq_mul]
    rw [FpA.getD_map_range _ _ r.2, sysRow, List.getD_append _ _ _ _ (by simp),
      List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    simp only [decVec, Fin.val_castAdd]
    rw [mul_comm]; rfl
  · rw [embed_apply]
    have hent : ∀ t : Fin e, decMat (decFp p) d (vs.length + e) (sysMat d off e vs) r
        (Fin.natAdd vs.length t) = if (r : ℕ) = off + t then 1 else 0 := by
      intro t
      simp only [decMat, sysMat]
      rw [FpA.getD_map_range _ _ r.2, sysRow, List.getD_append_right _ _ _ _ (by simp),
        List.length_map, Fin.val_natAdd, Nat.add_sub_cancel_left, FpA.getD_map_range _ _ t.2,
        FpA.decFp_singleton]
      by_cases h : (r : ℕ) = off + t <;> simp [h]
    simp only [hent, ite_mul, one_mul, zero_mul]
    split_ifs with hr
    · rw [Finset.sum_eq_single ⟨r - off, by omega⟩]
      · rw [ite_eq_left_iff.2 (fun h' => absurd (by simp; omega) h')]
      · intro t _ ht
        refine ite_eq_right_iff.2 fun h' => absurd ?_ ht
        ext
        simp
        omega
      · simp
    · refine Finset.sum_eq_zero fun t _ => ite_eq_right_iff.2 fun h' => ?_
      exact absurd ⟨by omega, by omega⟩ hr

omit hp in
theorem decVec_drop {n e : ℕ} (x : FVec) (t : Fin e) :
    (V[e] (x.drop n)) t = (V[n + e] x) (Fin.natAdd n t) := by
  simp only [decVec, Fin.val_natAdd]
  congr 1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **The projection to `U`**: if `w ∈ span(vs) ⊕ U`, then `w - projU w ∈ span(vs)`. -/
theorem projU_spec {d off e : ℕ} (vs : List FVec) (w : FVec)
    (hw : (V[d] w) ∈ spanVecs (decFp p) d vs ⊔ LinearMap.range (embed (p := p) d off e)) :
    (V[d] w) - embed (p := p) d off e (V[e] (projU p d off e vs w)) ∈
      spanVecs (decFp p) d vs := by
  -- a solution of the system exists
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hw
  have hspan : spanVecs (decFp p) d vs =
      Submodule.span (ZMod p) (Set.range fun k : Fin vs.length => V[d] vs[k]) := by
    unfold spanVecs
    congr 1
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
      exact ⟨⟨k, hk⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, List.getElem_mem k.2, rfl⟩
  rw [hspan] at hy ⊢
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hy
  obtain ⟨u, rfl⟩ := hz
  have hex : ∃ x : Fin (vs.length + e) → ZMod p,
      decMat (decFp p) d (vs.length + e) (sysMat d off e vs) *ᵥ x = V[d] w := by
    refine ⟨Fin.append c u, ?_⟩
    rw [sysMat_mulVec, ← hyz]
    simp only [Fin.append_left, Fin.append_right]
  rcases hs : FpLA.solve p d (vs.length + e) (sysMat d off e vs) w with _ | x
  · exact absurd hex ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
  · have hx := (FpLA.solve_some hs).1
    rw [sysMat_mulVec] at hx
    have hproj : (V[e] (projU p d off e vs w)) = fun t => (V[vs.length + e] x) (Fin.natAdd _ t) := by
      funext t
      rw [projU, hs, Option.getD_some, decVec_drop]
    rw [hproj, ← hx, add_sub_cancel_right]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-! ### Counting the layer index -/

omit hp in
theorem filter_count (Q : ℕ → Bool) : ∀ (n j : ℕ), j ≤ n → (∀ k < n, Q k = false ↔ k < j) →
    ((List.range n).filter fun k => !Q k).length = j
  | 0, j, hj, _ => by simp; omega
  | n + 1, j, hj, hQ => by
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hjn : j ≤ n
    · have hQn : Q n = true := by
        by_contra h
        have := (hQ n (by omega)).1 (by simpa using h)
        omega
      rw [filter_count Q n j hjn fun k hk => hQ k (by omega)]
      simp [hQn]
    · have hj' : j = n + 1 := by omega
      subst hj'
      have hQn : Q n = false := (hQ n (by omega)).2 (by omega)
      rw [filter_count Q n n le_rfl fun k hk => ⟨fun _ => hk, fun _ => (hQ k (by omega)).2 (by omega)⟩]
      simp [hQn]

/-! ### Invariant subspaces -/

section Inv

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] {S : Subgroup (GLin K V)}

theorem isInvariant_inf {A B : Submodule K V} (hA : IsInvariant S A) (hB : IsInvariant S B) :
    IsInvariant S (A ⊓ B) := fun h hh v hv => ⟨hA h hh v hv.1, hB h hh v hv.2⟩

theorem isInvariant_sup {A B : Submodule K V} (hA : IsInvariant S A) (hB : IsInvariant S B) :
    IsInvariant S (A ⊔ B) := by
  intro h hh v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  exact Submodule.add_mem_sup (hA h hh a ha) (hB h hh b hb)

end Inv

/-! ### The layer of an irreducible block -/

section Layer

variable {d off e : ℕ} {o : FlagOut} {H : Subgroup (GLin (ZMod p) (Vec p d))}

/-- The block `U`. -/
abbrev Ub (d off e : ℕ) : Submodule (ZMod p) (Vec p d) := LinearMap.range (embed (p := p) d off e)

theorem flag_succ (o : FlagOut) (k : ℕ) :
    FlagOut.flag p d o (k + 1) = spanVecs (decFp p) d (o.1.getD k []) := by
  simp [FlagOut.flag, vecSpan]

theorem flag_eq_vsOf (o : FlagOut) (j : ℕ) :
    FlagOut.flag p d o j = spanVecs (decFp p) d (vsOf o j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [FlagOut.flag, vsOf, spanVecs]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [flag_succ]
    simp [vsOf]

theorem flag_mono (hF : IsCompositionFlag H (FlagOut.len o) (FlagOut.flag p d o)) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ FlagOut.len o) : FlagOut.flag p d o a ≤ FlagOut.flag p d o b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (hF.irreducible b (by omega)).1.le

theorem Ub_ne_bot (hoe : off + e ≤ d) (he : 0 < e) : Ub (p := p) d off e ≠ ⊥ := by
  intro h
  have : embed (p := p) d off e (Pi.single ⟨0, he⟩ 1) ∈ Ub (p := p) d off e :=
    LinearMap.mem_range_self _ _
  rw [h, Submodule.mem_bot, embed_single hoe] at this
  exact one_ne_zero (congrFun this ⟨off + 0, by omega⟩ |>.symm.trans (by simp)).symm

/-- **The layer index**: `layJ` is the least `j` with `U ≤ V_{j+1}`, and `j < ℓ`. -/
theorem layJ_spec (hoe : off + e ≤ d) (he : 0 < e)
    (hF : IsCompositionFlag H (FlagOut.len o) (FlagOut.flag p d o)) :
    layJ p d off e o < FlagOut.len o ∧
      Ub (p := p) d off e ≤ FlagOut.flag p d o (layJ p d off e o + 1) ∧
      ∀ k < layJ p d off e o, ¬ Ub (p := p) d off e ≤ FlagOut.flag p d o (k + 1) := by
  classical
  set ℓ := FlagOut.len o
  have hℓ : 0 < ℓ := by
    by_contra h0
    have h0 : ℓ = 0 := by omega
    have := hF.top
    rw [h0, hF.zero] at this
    exact Ub_ne_bot hoe he (eq_bot_iff.2 (this ▸ le_top))
  have hex : ∃ k, Ub (p := p) d off e ≤ FlagOut.flag p d o (k + 1) :=
    ⟨ℓ - 1, by rw [Nat.sub_add_cancel hℓ, hF.top]; exact le_top⟩
  set j0 := Nat.find hex
  have hj0 : Ub (p := p) d off e ≤ FlagOut.flag p d o (j0 + 1) := Nat.find_spec hex
  have hj0ℓ : j0 < ℓ := by
    have := Nat.find_min' hex (show Ub (p := p) d off e ≤ FlagOut.flag p d o (ℓ - 1 + 1) by
      rw [Nat.sub_add_cancel hℓ, hF.top]; exact le_top)
    omega
  have hiff : ∀ k < ℓ, inFlagB p d off e (o.1.getD k []) = false ↔ k < j0 := by
    intro k hk
    rw [← Bool.not_eq_true, inFlagB_iff hoe, ← flag_succ]
    constructor
    · intro h
      by_contra hk'
      exact h (hj0.trans (flag_mono hF (by omega) (by omega)))
    · intro hk' h
      exact Nat.find_min hex hk' h
  have hcount : layJ p d off e o = j0 := filter_count _ ℓ j0 hj0ℓ.le hiff
  rw [hcount]
  exact ⟨hj0ℓ, hj0, fun k hk => Nat.find_min hex hk⟩

/-- **The layer meets `U` trivially, and `V_j ⊕ U = V_{j+1}`.** -/
theorem layer_disj_sup (hoe : off + e ≤ d) (he : 0 < e)
    (hF : IsCompositionFlag H (FlagOut.len o) (FlagOut.flag p d o))
    (hUinv : IsInvariant H (Ub (p := p) d off e))
    (hUirr : ∀ W, W ≤ Ub (p := p) d off e → IsInvariant H W → W = ⊥ ∨ W = Ub (p := p) d off e) :
    Ub (p := p) d off e ⊓ FlagOut.flag p d o (layJ p d off e o) = ⊥ ∧
      FlagOut.flag p d o (layJ p d off e o) ⊔ Ub (p := p) d off e =
        FlagOut.flag p d o (layJ p d off e o + 1) := by
  obtain ⟨hjℓ, hle, hmin⟩ := layJ_spec hoe he hF
  set j := layJ p d off e o
  have hnot : ¬ Ub (p := p) d off e ≤ FlagOut.flag p d o j := by
    intro h
    rcases Nat.eq_zero_or_pos j with h0 | hj
    · rw [h0, hF.zero] at h
      exact Ub_ne_bot hoe he (eq_bot_iff.2 h)
    · exact hmin (j - 1) (by omega) (by rwa [Nat.sub_add_cancel hj])
  refine ⟨?_, ?_⟩
  · rcases hUirr _ inf_le_left (isInvariant_inf hUinv (hF.invariant j hjℓ.le)) with h | h
    · exact h
    · exact absurd (h ▸ inf_le_right) hnot
  · rcases (hF.irreducible j hjℓ).2 _ (isInvariant_sup (hF.invariant j hjℓ.le) hUinv) le_sup_left
      (sup_le (hF.irreducible j hjℓ).1.le hle) with h | h
    · exact absurd (h ▸ le_sup_right) hnot
    · exact h

end Layer

/-! ### The blocks of the layer inside `U` -/

section Blocks

variable {d off e : ℕ} {o : FlagOut}

/-- The lifts of the block `α` of the layer `j`. -/
abbrev liftsOf (o : FlagOut) (j α : ℕ) : List FVec := (o.2.getD j []).getD α []

/-- The span `S_α ≤ F_p^e` of the basis of the block `α`. -/
abbrev Sb (p d off e : ℕ) (o : FlagOut) (j α : ℕ) : Submodule (ZMod p) (Fin e → ZMod p) :=
  spanVecs (decFp p) e (blockBasis p d off e o j α)

theorem map_spanVecs (n m : ℕ) (g : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p))
    (l : List FVec) :
    (spanVecs (decFp p) n l).map g = Submodule.span (ZMod p) {w | ∃ v ∈ l, g (V[n] v) = w} := by
  rw [spanVecs, Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩

/-- **The block `α` of the layer is `V_j ⊕ embed(S_α)`.** -/
theorem block_eq_Sb (j α : ℕ)
    (hlift : ∀ w ∈ liftsOf o j α, (V[d] w) ∈
      FlagOut.flag p d o j ⊔ LinearMap.range (embed (p := p) d off e)) :
    FlagOut.flag p d o j ⊔ (Sb p d off e o j α).map (embed (p := p) d off e) =
      FlagOut.block p d o j α := by
  have hS : Sb p d off e o j α = spanVecs (decFp p) e ((liftsOf o j α).map (projU p d off e (vsOf o j))) :=
    FpLA.spanBasis_span _ _
  have hX : (Sb p d off e o j α).map (embed (p := p) d off e) = Submodule.span (ZMod p)
      {x | ∃ w ∈ liftsOf o j α, embed (p := p) d off e (V[e] (projU p d off e (vsOf o j) w)) = x} := by
    rw [hS, map_spanVecs]
    congr 1
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, List.mem_map.2 ⟨w, hw, rfl⟩, rfl⟩
  have hproj : ∀ w ∈ liftsOf o j α, (V[d] w) -
      embed (p := p) d off e (V[e] (projU p d off e (vsOf o j) w)) ∈ FlagOut.flag p d o j := by
    intro w hw
    rw [flag_eq_vsOf] at hlift ⊢
    exact projU_spec _ _ (hlift w hw)
  have hw_mem : ∀ w ∈ liftsOf o j α, (V[d] w) ∈ FlagOut.block p d o j α := fun w hw =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨w, hw, rfl⟩)
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rw [hX, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    have := (FlagOut.block p d o j α).sub_mem (hw_mem w hw) (Submodule.mem_sup_left (hproj w hw))
    rwa [sub_sub_cancel] at this
  · refine sup_le le_sup_left ?_
    rw [vecSpan, spanVecs, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    have h1 := Submodule.mem_sup_left (S := FlagOut.flag p d o j)
      (T := (Sb p d off e o j α).map (embed (p := p) d off e)) (hproj w hw)
    have h2 : embed (p := p) d off e (V[e] (projU p d off e (vsOf o j) w)) ∈
        FlagOut.flag p d o j ⊔ (Sb p d off e o j α).map (embed (p := p) d off e) :=
      Submodule.mem_sup_right (by rw [hX]; exact Submodule.subset_span ⟨w, hw, rfl⟩)
    have := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at this

/-- **The spans `S_α` are independent and span `F_p^e`** (from the decomposition of the layer). -/
theorem Sb_indep_top (hoe : off + e ≤ d) (j : ℕ)
    (hdec : IsDecompRel (k := FlagOut.nblocks o j) (FlagOut.flag p d o j)
      (FlagOut.flag p d o (j + 1)) (fun a => FlagOut.block p d o j a))
    (hdisj : LinearMap.range (embed (p := p) d off e) ⊓ FlagOut.flag p d o j = ⊥)
    (hsup : FlagOut.flag p d o j ⊔ LinearMap.range (embed (p := p) d off e) =
      FlagOut.flag p d o (j + 1))
    (hblk : ∀ α < FlagOut.nblocks o j,
      FlagOut.flag p d o j ⊔ (Sb p d off e o j α).map (embed (p := p) d off e) =
        FlagOut.block p d o j α) :
    iSupIndep (fun α : Fin (FlagOut.nblocks o j) => Sb p d off e o j α) ∧
      (⨆ α : Fin (FlagOut.nblocks o j), Sb p d off e o j α) = ⊤ := by
  set U := LinearMap.range (embed (p := p) d off e)
  set F := FlagOut.flag p d o j
  set X : Fin (FlagOut.nblocks o j) → Submodule (ZMod p) (Vec p d) :=
    fun α => (Sb p d off e o j α).map (embed (p := p) d off e)
  have hinj := embed_injective (p := p) hoe
  have hXU : ∀ α, X α ≤ U := fun α => LinearMap.map_le_range
  have hY : ∀ α : Fin (FlagOut.nblocks o j), FlagOut.block p d o j α = F ⊔ X α :=
    fun α => (hblk α α.2).symm
  -- `⨆ X = U`
  have hFX : F ⊔ ⨆ α, X α = FlagOut.flag p d o (j + 1) := by
    rw [← hdec.2.1]
    apply le_antisymm
    · exact sup_le le_sup_left (iSup_le fun α => le_sup_of_le_right
        (le_iSup_of_le α (by dsimp only; rw [hY]; exact le_sup_right)))
    · exact sup_le le_sup_left (iSup_le fun α => by
        dsimp only; rw [hY]; exact sup_le le_sup_left (le_sup_of_le_right (le_iSup_of_le α le_rfl)))
  have hXsup : (⨆ α, X α) = U := by
    have hle : (⨆ α, X α) ≤ U := iSup_le hXU
    have := sup_inf_assoc_of_le F hle
    rw [sup_comm, hFX, ← hsup, inf_eq_right.2 le_sup_right, inf_comm, hdisj, sup_bot_eq] at this
    exact this.symm
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro α
    rw [disjoint_iff]
    apply Submodule.map_injective_of_injective hinj
    rw [Submodule.map_inf _ hinj, Submodule.map_bot, Submodule.map_iSup]
    simp only [Submodule.map_iSup]
    rw [← le_bot_iff, ← hdisj]
    refine le_inf (inf_le_left.trans (hXU α)) ?_
    have h3 := (hdec.2.2 α)
    rw [← h3]
    refine le_inf (inf_le_left.trans (by dsimp only; rw [hY]; exact le_sup_right)) ?_
    refine inf_le_right.trans (iSup₂_le fun β hβ => le_sup_of_le_right ?_)
    exact le_iSup₂_of_le β hβ (by dsimp only; rw [hY]; exact le_sup_right)
  · apply Submodule.map_injective_of_injective hinj
    rw [Submodule.map_iSup, Submodule.map_top]
    exact hXsup

end Blocks

/-! ### Counting and indexing the columns -/

section Columns

theorem spanVecs_eq_span_range (n : ℕ) (l : List FVec) :
    spanVecs (decFp p) n l = Submodule.span (ZMod p) (Set.range fun k : Fin l.length => V[n] l[k]) := by
  unfold spanVecs
  congr 1
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
    exact ⟨⟨k, hk⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, List.getElem_mem k.2, rfl⟩

/-- **Bases of independent spans that span everything have `e` vectors in all.** -/
theorem sum_length_eq {n e : ℕ} (L : Fin n → List FVec)
    (hli : ∀ α, LinearIndependent (ZMod p) fun i : Fin (L α).length => V[e] (L α)[i])
    (hind : iSupIndep fun α => spanVecs (decFp p) e (L α))
    (htop : (⨆ α, spanVecs (decFp p) e (L α)) = ⊤) : ∑ α, (L α).length = e := by
  let b : ∀ α, Module.Basis (Fin (L α).length) (ZMod p) (spanVecs (decFp p) e (L α)) := fun α =>
    (Module.Basis.span (hli α)).map (LinearEquiv.ofEq _ _ (spanVecs_eq_span_range e (L α)).symm)
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  have := Module.finrank_eq_card_basis (hint.collectedBasis b)
  rw [Module.finrank_fin_fun, Fintype.card_sigma] at this
  simpa using this.symm

theorem spanVecs_flatMap (n nb : ℕ) (L : ℕ → List FVec) :
    spanVecs (decFp p) n ((List.range nb).flatMap L) =
      ⨆ α : Fin nb, spanVecs (decFp p) n (L α) := by
  unfold spanVecs
  rw [← Submodule.span_iUnion]
  congr 1
  ext w
  simp only [List.mem_flatMap, List.mem_range, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨v, ⟨α, hα, hv⟩, rfl⟩; exact ⟨⟨α, hα⟩, v, hv, rfl⟩
  · rintro ⟨α, v, hv, rfl⟩; exact ⟨v, ⟨α, α.2, hv⟩, rfl⟩

omit hp in
theorem length_flatMap_range_le {β : Type*} (L : ℕ → List β) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).flatMap L).length ≤ ((List.range b).flatMap L).length := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.flatMap_append, List.length_append]
  omega

omit hp in
theorem length_flatMap_range_succ {β : Type*} (L : ℕ → List β) (a : ℕ) :
    ((List.range (a + 1)).flatMap L).length = ((List.range a).flatMap L).length + (L a).length := by
  rw [List.range_succ, List.flatMap_append, List.length_append]
  simp

omit hp in
theorem getD_flatMap_range {β : Type*} (L : ℕ → List β) (x : β) :
    ∀ n α t, α < n → t < (L α).length →
      ((List.range n).flatMap L).getD (((List.range α).flatMap L).length + t) x = (L α).getD t x
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, α, t, hα, ht => by
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hα with hα | rfl
    · have hle := length_flatMap_range_le L (show α + 1 ≤ n by omega)
      rw [length_flatMap_range_succ] at hle
      rw [List.getD_append _ _ _ _ (by omega), getD_flatMap_range L x n α t hα ht]
    · rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      simp

omit hp in
theorem take_bs_sum {β : Type*} (L : ℕ → List β) {nb α : ℕ} (h : α ≤ nb) :
    (((List.range nb).map fun a => (L a).length).take α).sum =
      ((List.range α).flatMap L).length := by
  rw [← List.map_take, List.take_range, min_eq_left h, List.length_flatMap]

/-- The decoded column matrix. -/
theorem decMat_colMat (e : ℕ) (cols : List FVec) (r c : Fin e) :
    decMat (decFp p) e e (colMat p e cols) r c = (V[e] (cols.getD c [])) r := by
  simp only [decMat, colMat]
  rw [FpA.getD_map_range _ _ r.2, FpA.getD_map_range _ _ c.2, FpA.decFp_singleton, FpA.cast_md]
  rfl

theorem colMat_wf (e : ℕ) (cols : List FVec) : WellFormedMat p 1 e e (colMat p e cols) := by
  refine ⟨by simp [colMat], fun r hr => ?_⟩
  simp only [colMat, List.mem_map, List.mem_range] at hr
  obtain ⟨k, -, rfl⟩ := hr
  refine ⟨by simp, fun x hx => ?_⟩
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨l, -, rfl⟩ := hx
  exact ⟨rfl, fun a ha => by
    simp only [List.mem_singleton] at ha
    exact ha ▸ FpA.md_lt _⟩

theorem matInvP_wf (e : ℕ) (A : FMat) : WellFormedMat p 1 e e (FpA.matInvP p e A) := by
  refine ⟨by simp [FpA.matInvP], fun r hr => ?_⟩
  simp only [FpA.matInvP, List.mem_map, List.mem_range] at hr
  obtain ⟨k, -, rfl⟩ := hr
  refine ⟨by simp, fun x hx => ?_⟩
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨l, -, rfl⟩ := hx
  exact ⟨rfl, fun a ha => by
    simp only [List.mem_singleton] at ha
    exact ha ▸ FpA.md_lt _⟩

/-- **The column matrix is invertible** when its `e` columns span `F_p^e`. -/
theorem colMat_isUnit {e : ℕ} {cols : List FVec} (hlen : cols.length = e)
    (htop : spanVecs (decFp p) e cols = ⊤) : IsUnit (decMat (decFp p) e e (colMat p e cols)) := by
  rw [← Matrix.mulVec_surjective_iff_isUnit]
  have hrange : LinearMap.range (decMat (decFp p) e e (colMat p e cols)).mulVecLin = ⊤ := by
    rw [Matrix.range_mulVecLin, ← htop, spanVecs_eq_span_range]
    congr 1
    ext w
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨⟨c, by omega⟩, ?_⟩
      funext r
      rw [Matrix.col_apply, decMat_colMat, List.getD_eq_getElem _ _ (by omega)]
      rfl
    · rintro ⟨k, rfl⟩
      refine ⟨⟨k, by omega⟩, ?_⟩
      funext r
      rw [Matrix.col_apply, decMat_colMat, List.getD_eq_getElem _ _ (by simp)]
      rfl
  intro w
  obtain ⟨v, hv⟩ := (LinearMap.range_eq_top.1 hrange) w
  exact ⟨v, hv⟩

theorem single_mem_blockSub' {n : ℕ} {bs : List ℕ} {α : ℕ} {k : Fin n} (hk : inBlock bs α k) :
    (Pi.single k 1 : Fin n → ZMod p) ∈ blockSub p n bs α := by
  simp only [blockSub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]
  intro k' hk'
  exact Pi.single_eq_of_ne (fun h => hk' (by rw [h]; exact hk)) 1

theorem blockSub_eq_span (n : ℕ) (bs : List ℕ) (α : ℕ) :
    blockSub p n bs α =
      Submodule.span (ZMod p) {v | ∃ k : Fin n, inBlock bs α k ∧ Pi.single k 1 = v} := by
  apply le_antisymm
  · intro v hv
    simp only [blockSub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply] at hv
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : inBlock bs α k
    · rw [show (Pi.single k (v k) : Fin n → ZMod p) = v k • Pi.single k 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · rw [hv k hk, Pi.single_zero]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact single_mem_blockSub' hk

/-- **The image of a coordinate block under the column matrix** is the span of the corresponding
listed vectors. -/
theorem map_colMat_blockSub {e nb : ℕ} (L : ℕ → List FVec)
    (hlen : ((List.range nb).flatMap L).length = e) {α : ℕ} (hα : α < nb) :
    (blockSub p e ((List.range nb).map fun a => (L a).length) α).map
        (Matrix.toLin' (decMat (decFp p) e e (colMat p e ((List.range nb).flatMap L)))) =
      spanVecs (decFp p) e (L α) := by
  set cols := (List.range nb).flatMap L
  set o := ((List.range α).flatMap L).length
  have hoff : o + (L α).length ≤ e := by
    rw [← hlen, ← length_flatMap_range_succ]
    exact length_flatMap_range_le L hα
  have hin : ∀ k : ℕ, inBlock ((List.range nb).map fun a => (L a).length) α k ↔
      o ≤ k ∧ k < o + (L α).length := by
    intro k
    unfold inBlock
    rw [take_bs_sum L hα.le, take_bs_sum L hα, length_flatMap_range_succ]
  rw [blockSub_eq_span, Submodule.map_span, spanVecs]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    rw [hin] at hk
    obtain ⟨t, ht⟩ : ∃ t, (k : ℕ) = o + t := ⟨k - o, by omega⟩
    have htl : t < (L α).length := by omega
    refine ⟨(L α)[t], List.getElem_mem htl, ?_⟩
    funext r
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply, decMat_colMat, ht,
      getD_flatMap_range L [] nb α t hα htl, List.getD_eq_getElem _ _ htl]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨t, htl, rfl⟩ := List.mem_iff_getElem.1 hv
    refine ⟨Pi.single ⟨o + t, by omega⟩ 1, ⟨⟨o + t, by omega⟩, by rw [hin]; exact ⟨Nat.le_add_right _ _, by dsimp only; omega⟩, rfl⟩, ?_⟩
    funext r
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply, decMat_colMat]
    simp only
    rw [getD_flatMap_range L [] nb α t hα htl, List.getD_eq_getElem _ _ htl]

end Columns

/-! ### Correctness of the layer data -/

omit hp in
theorem list_sum_map_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i : Fin n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_map_range f n,
      Fin.sum_univ_castSucc]
    simp

/-- **Correctness of the layer data** (`rewrite:step-evaluate`): for an irreducible invariant block
`U` (the coordinates `[off, off + e)`, `e > 0`) of a group `H` with an invariant composition flag
whose layers are decomposed into blocks, `layCore` returns a layer `j` with `U ≤ V_{j+1}`,
`U ∩ V_j = 0`, an invertible `T` with its inverse, and block dimensions `bs` such that the `α`-th
column block of `T` spans `U ∩ B_α` modulo `V_j`. -/
theorem layCore_spec {d off e : ℕ} (hoe : off + e ≤ d) (he : 0 < e) {o : FlagOut}
    {H : Subgroup (GLin (ZMod p) (Vec p d))}
    (hF : IsCompositionFlag H (FlagOut.len o) (FlagOut.flag p d o))
    (hdecomp : ∀ i < FlagOut.len o, IsDecompRel (k := FlagOut.nblocks o i) (FlagOut.flag p d o i)
      (FlagOut.flag p d o (i + 1)) (fun a => FlagOut.block p d o i a))
    (hUinv : IsInvariant H (Ub (p := p) d off e))
    (hUirr : ∀ W, W ≤ Ub (p := p) d off e → IsInvariant H W → W = ⊥ ∨ W = Ub (p := p) d off e) :
    (layCore p d off e o).1 < FlagOut.len o ∧
    WellFormedMat p 1 e e (layCore p d off e o).2.1 ∧
    WellFormedMat p 1 e e (layCore p d off e o).2.2.1 ∧
    decMat (decFp p) e e (layCore p d off e o).2.1 *
      decMat (decFp p) e e (layCore p d off e o).2.2.1 = 1 ∧
    (layCore p d off e o).2.2.2.length = FlagOut.nblocks o (layCore p d off e o).1 ∧
    (∀ b ∈ (layCore p d off e o).2.2.2, 0 < b) ∧
    (layCore p d off e o).2.2.2.sum = e ∧
    Ub (p := p) d off e ≤ FlagOut.flag p d o ((layCore p d off e o).1 + 1) ∧
    Ub (p := p) d off e ⊓ FlagOut.flag p d o (layCore p d off e o).1 = ⊥ ∧
    ∀ α < FlagOut.nblocks o (layCore p d off e o).1,
      FlagOut.flag p d o (layCore p d off e o).1 ⊔
          (blockSub p e (layCore p d off e o).2.2.2 α).map
            (embed (p := p) d off e ∘ₗ
              Matrix.toLin' (decMat (decFp p) e e (layCore p d off e o).2.1)) =
        FlagOut.block p d o (layCore p d off e o).1 α := by
  obtain ⟨hjℓ, hle, -⟩ := layJ_spec hoe he hF
  obtain ⟨hdisj, hsup⟩ := layer_disj_sup hoe he hF hUinv hUirr
  simp only [layCore]
  set j := layJ p d off e o
  set nb := FlagOut.nblocks o j
  have hdec := hdecomp j hjℓ
  have hlift : ∀ α < nb, ∀ w ∈ liftsOf o j α, (V[d] w) ∈
      FlagOut.flag p d o j ⊔ LinearMap.range (embed (p := p) d off e) := by
    intro α hα w hw
    rw [hsup]
    exact (hdec.1 ⟨α, hα⟩).2 (Submodule.mem_sup_right (Submodule.subset_span ⟨w, hw, rfl⟩))
  have hblk : ∀ α < nb, FlagOut.flag p d o j ⊔ (Sb p d off e o j α).map (embed (p := p) d off e) =
      FlagOut.block p d o j α := fun α hα => block_eq_Sb j α (hlift α hα)
  obtain ⟨hind, htop⟩ := Sb_indep_top hoe j hdec hdisj hsup hblk
  have hsum : ∑ α : Fin nb, (blockBasis p d off e o j α).length = e :=
    sum_length_eq (fun α : Fin nb => blockBasis p d off e o j α)
      (fun α => FpLA.spanBasis_linearIndependent _ _) hind htop
  have hlen : (colsOf p d off e o j).length = e := by
    rw [colsOf, List.length_flatMap, list_sum_map_range]
    exact hsum
  have htopc : spanVecs (decFp p) e (colsOf p d off e o j) = ⊤ := by
    rw [colsOf, spanVecs_flatMap]
    exact htop
  have hU := colMat_isUnit hlen htopc
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hU
  have hTi : decMat (decFp p) e e (FpA.matInvP p e (colMat p e (colsOf p d off e o j))) =
      (decMat (decFp p) e e (colMat p e (colsOf p d off e o j)))⁻¹ :=
    FpA.decMat_matInvP e _ (Matrix.mul_nonsing_inv _ hdet)
  refine ⟨hjℓ, colMat_wf _ _, matInvP_wf _ _, by rw [hTi]; exact Matrix.mul_nonsing_inv _ hdet,
    by simp [bsOf, nb], ?_, ?_, hle, hdisj, ?_⟩
  · intro b hb
    simp only [bsOf, List.mem_map, List.mem_range] at hb
    obtain ⟨α, hα, rfl⟩ := hb
    by_contra h0
    have hnil : blockBasis p d off e o j α = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hS : Sb p d off e o j α = ⊥ := by simp [Sb, hnil, spanVecs]
    have h1 := hblk α hα
    rw [hS, Submodule.map_bot, sup_bot_eq] at h1
    exact (hdec.1 ⟨α, hα⟩).1.ne h1
  · rw [bsOf, list_sum_map_range]
    exact hsum
  · intro α hα
    rw [Submodule.map_comp, bsOf, colsOf, map_colMat_blockSub _ (by rw [← colsOf]; exact hlen) hα]
    exact hblk α hα

end GroupIso.W4Convert
