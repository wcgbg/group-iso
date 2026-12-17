import GroupIso.GroupIsoSec.ModuleTransport.Basic

/-!
# Socles, adapted bases and the quotient instance

`group:finding-the-socle`, `group:matching-socle-its-quotient` (in the proof of `group:module-transport`). The mathematical
facts that the recursion uses:

* `socle_invariant`, `socle_ne_bot`: the socle is invariant, and it is nonzero on a nonzero space
  (a nonzero invariant subspace of least dimension is simple);
* `socle_map_eq`: an invertible intertwiner `A θ(q) = θ'(σ q) A`, with `σ` a bijection of the
  group, maps the socle of `θ` onto the socle of `θ'` (`group:finding-the-socle`, "Compatible pairs must match
  `U` with `U'`");
* `finrank_colSpan`, `colSpan_top`, `colSpan_zero`, `mem_colSpan_iff`: the first `s` columns of an
  invertible matrix span a subspace of dimension `s`;
* `lower_zero`, `lowerRight_mul`, `quotRep`: if the first `s` columns of `P` span an invariant
  subspace, `P⁻¹ θ(q) P` is block upper triangular and its lower right block is a representation,
  the action on the quotient;
* for instances: `quotInst_valid` (the quotient instance is valid), `spec_none_of_ne` (different
  socle dimensions leave no compatible pair), `semisimple_of_le` and `socle_s_ne_zero`.
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Module GroupIso.CayleyTable

section General

variable {K : Type*} [Field K] {G : Type*} [Monoid G] {a : ℕ}

theorem invariant_sSup {θ : G →* Matrix (Fin a) (Fin a) K} {S : Set (Submodule K (Fin a → K))}
    (h : ∀ W ∈ S, Invariant θ W) : Invariant θ (sSup S) := by
  intro q v hv
  have hle : sSup S ≤ (sSup S).comap (Matrix.toLin' (θ q)) := by
    refine sSup_le fun W hW w hw => ?_
    simp only [Submodule.mem_comap, Matrix.toLin'_apply]
    exact le_sSup hW (h W hW q w hw)
  exact hle hv

theorem socle_invariant (θ : G →* Matrix (Fin a) (Fin a) K) : Invariant θ (socle θ) :=
  invariant_sSup fun _ hW => hW.1

theorem invariant_top (θ : G →* Matrix (Fin a) (Fin a) K) : Invariant θ ⊤ :=
  fun _ _ _ => Submodule.mem_top

/-- A nonzero invariant subspace of least dimension is simple. -/
theorem exists_isSimpleSub (θ : G →* Matrix (Fin a) (Fin a) K)
    (h : ∃ W, Invariant θ W ∧ W ≠ ⊥) : ∃ W, IsSimpleSub θ W := by
  classical
  have hP : ∃ n, ∃ W, Invariant θ W ∧ W ≠ ⊥ ∧ finrank K W = n :=
    let ⟨W, h1, h2⟩ := h; ⟨_, W, h1, h2, rfl⟩
  obtain ⟨W, hW1, hW2, hW3⟩ := Nat.find_spec hP
  refine ⟨W, hW1, hW2, fun W' h1 h2 => ?_⟩
  by_cases h0 : W' = ⊥
  · exact Or.inl h0
  · right
    have := Nat.find_min' hP ⟨W', h1, h0, rfl⟩
    exact Submodule.eq_of_le_of_finrank_le h2 (by omega)

/-- The socle of a nonzero space is nonzero. -/
theorem socle_ne_bot (θ : G →* Matrix (Fin a) (Fin a) K) (ha : 0 < a) : socle θ ≠ ⊥ := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  obtain ⟨W, hW⟩ := exists_isSimpleSub θ ⟨⊤, invariant_top θ, bot_ne_top.symm⟩
  intro h
  exact hW.2.1 (le_bot_iff.1 (h ▸ le_sSup hW))

/-- Invariance is transported along an intertwiner `A θ(q) = θ'(σ q) A`, `σ` surjective. -/
theorem invariant_map {θ θ' : G →* Matrix (Fin a) (Fin a) K} {A : Matrix (Fin a) (Fin a) K}
    {σ : G → G} (hσ : Function.Surjective σ) (hA : ∀ q, A * θ q = θ' (σ q) * A)
    {W : Submodule K (Fin a → K)} (hW : Invariant θ W) :
    Invariant θ' (W.map (Matrix.toLin' A)) := by
  intro q' v hv
  obtain ⟨q, rfl⟩ := hσ q'
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
  refine Submodule.mem_map.2 ⟨θ q *ᵥ w, hW q w hw, ?_⟩
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hA q]

theorem map_map_toLin' {A B : Matrix (Fin a) (Fin a) K} (hBA : B * A = 1)
    (W : Submodule K (Fin a → K)) :
    (W.map (Matrix.toLin' A)).map (Matrix.toLin' B) = W := by
  rw [← Submodule.map_comp, ← Matrix.toLin'_mul, hBA, Matrix.toLin'_one, Submodule.map_id]

/-- Simplicity is transported along an invertible intertwiner. -/
theorem isSimpleSub_map {θ θ' : G →* Matrix (Fin a) (Fin a) K} {A B : Matrix (Fin a) (Fin a) K}
    (hBA : B * A = 1) (hAB : A * B = 1) {σ τ : G → G} (hσ : Function.Surjective σ)
    (hτ : Function.Surjective τ) (hA : ∀ q, A * θ q = θ' (σ q) * A)
    (hB : ∀ q, B * θ' q = θ (τ q) * B) {W : Submodule K (Fin a → K)} (hW : IsSimpleSub θ W) :
    IsSimpleSub θ' (W.map (Matrix.toLin' A)) := by
  refine ⟨invariant_map hσ hA hW.1, fun h => hW.2.1 ?_, fun W' h1 h2 => ?_⟩
  · rw [← map_map_toLin' hBA W, h, Submodule.map_bot]
  · have hB' := invariant_map hτ hB h1
    have hle : W'.map (Matrix.toLin' B) ≤ W := by
      have := Submodule.map_mono (f := Matrix.toLin' B) h2
      rwa [map_map_toLin' hBA] at this
    rcases hW.2.2 _ hB' hle with h | h
    · left
      rw [← map_map_toLin' hAB W', h, Submodule.map_bot]
    · right
      rw [← map_map_toLin' hAB W', h]

/-- An invertible intertwiner maps the socle into the socle. -/
theorem socle_map_le {θ θ' : G →* Matrix (Fin a) (Fin a) K} {A B : Matrix (Fin a) (Fin a) K}
    (hBA : B * A = 1) (hAB : A * B = 1) {σ τ : G → G} (hσ : Function.Surjective σ)
    (hτ : Function.Surjective τ) (hA : ∀ q, A * θ q = θ' (σ q) * A)
    (hB : ∀ q, B * θ' q = θ (τ q) * B) :
    (socle θ).map (Matrix.toLin' A) ≤ socle θ' := by
  rw [Submodule.map_le_iff_le_comap]
  refine sSup_le fun W hW => ?_
  rw [← Submodule.map_le_iff_le_comap]
  exact le_sSup (isSimpleSub_map hBA hAB hσ hτ hA hB hW)

/-- **Compatible maps match the socles** (`group:finding-the-socle`): an invertible intertwiner
`A θ(q) = θ'(σ q) A` maps the socle of `θ` onto the socle of `θ'`. -/
theorem socle_map_eq {θ θ' : G →* Matrix (Fin a) (Fin a) K} {A B : Matrix (Fin a) (Fin a) K}
    (hBA : B * A = 1) (hAB : A * B = 1) {σ τ : G → G} (hσ : Function.Surjective σ)
    (hτ : Function.Surjective τ) (hA : ∀ q, A * θ q = θ' (σ q) * A)
    (hB : ∀ q, B * θ' q = θ (τ q) * B) :
    (socle θ).map (Matrix.toLin' A) = socle θ' := by
  refine le_antisymm (socle_map_le hBA hAB hσ hτ hA hB) ?_
  have h := Submodule.map_mono (f := Matrix.toLin' A) (socle_map_le hAB hBA hτ hσ hB hA)
  rwa [map_map_toLin' hAB] at h

theorem finrank_socle_eq {θ θ' : G →* Matrix (Fin a) (Fin a) K} {A B : Matrix (Fin a) (Fin a) K}
    (hBA : B * A = 1) (hAB : A * B = 1) {σ τ : G → G} (hσ : Function.Surjective σ)
    (hτ : Function.Surjective τ) (hA : ∀ q, A * θ q = θ' (σ q) * A)
    (hB : ∀ q, B * θ' q = θ (τ q) * B) :
    finrank K (socle θ) = finrank K (socle θ') := by
  rw [← socle_map_eq hBA hAB hσ hτ hA hB]
  have hinj : Function.Injective (Matrix.toLin' A) := fun v w h => by
    have := congrArg (Matrix.toLin' B) h
    simpa only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] using this
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (socle θ)))

/-! ### Column spans -/

theorem mem_colSpan_iff {s : ℕ} {P : Matrix (Fin a) (Fin a) K} {v : Fin a → K} :
    v ∈ colSpan s P ↔ ∃ c : Fin a → K, (∀ i : Fin a, s ≤ (i : ℕ) → c i = 0) ∧ v = P *ᵥ c := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      refine ⟨Pi.single j 1, fun i hi => ?_, ?_⟩
      · simp only [Pi.single_apply]
        split_ifs with h
        · subst h; omega
        · rfl
      · ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨d, hd, rfl⟩ := hy
      exact ⟨c + d, fun i hi => by simp [hc i hi, hd i hi], by rw [Matrix.mulVec_add]⟩
    | smul r x _ hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨r • c, fun i hi => by simp [hc i hi], by rw [Matrix.mulVec_smul]⟩
  · rintro ⟨c, hc, rfl⟩
    have hc' : c = ∑ j, c j • Pi.single j 1 := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hc', Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.mulVec_smul]
    by_cases hj : (j : ℕ) < s
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, ?_⟩)
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · rw [hc j (by omega), zero_smul]
      exact Submodule.zero_mem _

theorem colSpan_zero (P : Matrix (Fin a) (Fin a) K) : colSpan 0 P = ⊥ := by
  rw [colSpan, Submodule.span_eq_bot]
  rintro _ ⟨j, hj, -⟩
  omega

theorem finrank_colSpan {s : ℕ} {P : Matrix (Fin a) (Fin a) K} (hP : IsUnit P) (hs : s ≤ a) :
    finrank K (colSpan s P) = s := by
  classical
  have hset : {v | ∃ j : Fin a, (j : ℕ) < s ∧ v = fun i => P i j} =
      Set.range (fun j : {j : Fin a // (j : ℕ) < s} => P.col j.1) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, rfl⟩
  have hli : LinearIndependent K (fun j : {j : Fin a // (j : ℕ) < s} => P.col j.1) :=
    (Matrix.linearIndependent_cols_of_isUnit hP).comp _ Subtype.val_injective
  rw [colSpan, hset, finrank_span_eq_card hli]
  refine Fintype.card_congr' rfl |>.trans ?_
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter fun j : Fin a => (j : ℕ) < s) =
      (Finset.range s).attachFin (fun i hi => by simp at hi; omega) := by
    ext j
    simp
  rw [this, Finset.card_attachFin, Finset.card_range]

theorem colSpan_top {P : Matrix (Fin a) (Fin a) K} (hP : IsUnit P) : colSpan a P = ⊤ :=
  Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_colSpan hP le_rfl, finrank_top,
    Module.finrank_fin_fun])

/-! ### Block triangular form and the action on the quotient -/

/-- If the first `s` columns of an invertible `P` span an invariant subspace, the lower left block
of `P⁻¹ θ(q) P` vanishes. -/
theorem lower_zero {θ : G →* Matrix (Fin a) (Fin a) K} {s : ℕ} {P : Matrix (Fin a) (Fin a) K}
    (hP : IsUnit P) (hinv : Invariant θ (colSpan s P)) (q : G) (i j : Fin a) (hi : s ≤ (i : ℕ))
    (hj : (j : ℕ) < s) : (P⁻¹ * θ q * P) i j = 0 := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have hcol : (fun i => P i j) ∈ colSpan s P := Submodule.subset_span ⟨j, hj, rfl⟩
  obtain ⟨c, hc, hv⟩ := mem_colSpan_iff.1 (hinv q _ hcol)
  have hPj : P *ᵥ Pi.single j 1 = fun i => P i j := by
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have key : (P⁻¹ * θ q * P) *ᵥ Pi.single j 1 = c := by
    rw [← Matrix.mulVec_mulVec, hPj, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
  have := congrFun key i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  rw [this, hc i hi]

theorem lowerRight_mul {s : ℕ} {X Y : Matrix (Fin a) (Fin a) K}
    (hX : ∀ i j : Fin a, s ≤ (i : ℕ) → (j : ℕ) < s → X i j = 0) :
    lowerRight s (X * Y) = lowerRight s X * lowerRight s Y := by
  ext i j
  simp only [lowerRight, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (fun k : Fin (a - s) => (⟨s + k, by have := k.2; omega⟩ : Fin a))
    (fun k k' h => by simpa [Fin.ext_iff] using h) _ _ (fun k hk => ?_) (fun k => rfl)
  have hks : (k : ℕ) < s := by
    by_contra h
    have hk2 := k.2
    exact hk ⟨⟨k - s, by omega⟩, by ext; simp only; omega⟩
  rw [hX _ k (by simp) hks, zero_mul]

theorem lowerRight_one (s : ℕ) : lowerRight s (1 : Matrix (Fin a) (Fin a) K) = 1 := by
  ext i j
  simp only [lowerRight, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- The action on the quotient by the invariant span of the first `s` columns of `P`. -/
noncomputable def quotRep (θ : G →* Matrix (Fin a) (Fin a) K) (s : ℕ) (P : Matrix (Fin a) (Fin a) K)
    (hP : IsUnit P) (hinv : Invariant θ (colSpan s P)) :
    G →* Matrix (Fin (a - s)) (Fin (a - s)) K where
  toFun q := lowerRight s (P⁻¹ * θ q * P)
  map_one' := by
    rw [map_one, Matrix.mul_one, Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).1 hP),
      lowerRight_one]
  map_mul' q r := by
    have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
    have : P⁻¹ * θ (q * r) * P = (P⁻¹ * θ q * P) * (P⁻¹ * θ r * P) := by
      rw [map_mul]
      calc P⁻¹ * (θ q * θ r) * P = P⁻¹ * θ q * (P * P⁻¹) * θ r * P := by
            rw [Matrix.mul_nonsing_inv P hdet]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = (P⁻¹ * θ q * P) * (P⁻¹ * θ r * P) := by simp only [Matrix.mul_assoc]
    show lowerRight s (P⁻¹ * θ (q * r) * P) =
      lowerRight s (P⁻¹ * θ q * P) * lowerRight s (P⁻¹ * θ r * P)
    rw [this, lowerRight_mul (lower_zero hP hinv q)]

end General

/-! ### Consequences for instances -/

section Instances

variable {A : ActedTable} {hQ : IsGroupTable A.Q} {a : ℕ}

/-- The quotient matrices of socle data are well formed and are the values on the generators of a
representation (the action on the quotient by the socle). -/
theorem SocleSpec.quot (hp : A.p.Prime)
    {θ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)} {o : SocleOut}
    (S : SocleSpec A hQ a θ o) (hgens : ∀ q ∈ A.qgens, q < A.Q.length) {k : ℕ}
    (hk : k = a - o.s) :
    (∀ M ∈ o.θV, WellFormedMat A.p 1 k k M) ∧
      ∃ θV : (letI := hQ.group; TableGroup A.Q →* Matrix (Fin k) (Fin k) (ZMod A.p)),
        A.QHomOK hQ (o.θV.map (decMat (decFp A.p) k k)) θV := by
  have := Fact.mk hp
  let := hQ.group
  subst hk
  obtain ⟨-, hP, -, hcol, hlen, hgen⟩ := S
  have hinv : Invariant θ (colSpan o.s (decMat (decFp A.p) a a o.P)) := hcol ▸ socle_invariant θ
  refine ⟨fun M hM => ?_, quotRep θ o.s _ hP hinv, fun r hr h => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hM
    have hr' : r < A.qgens.length := hlen ▸ hr
    have := (hgen r hr' (hgens _ (List.getElem_mem hr'))).1
    rwa [List.getD_eq_getElem _ _ hr] at this
  · rw [List.getD_eq_getElem _ _ (by simp [hlen, hr]), List.getElem_map, ← List.getD_eq_getElem _ []
      (by rw [hlen]; exact hr), (hgen r hr h).2]
    rfl

theorem SocleSpec.finrank (hp : A.p.Prime)
    {θ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)} {o : SocleOut}
    (S : SocleSpec A hQ a θ o) : letI := hQ.group; finrank (ZMod A.p) (socle θ) = o.s := by
  have := Fact.mk hp
  obtain ⟨-, hP, hs, hcol, -⟩ := S
  rw [← hcol, finrank_colSpan hP hs]

/-- **The quotient instance is valid** (`group:matching-socle-its-quotient`). -/
theorem quotInst_valid {I : ModuleCompatInst} {d : SocleOut × SocleOut} (hI : I.Valid)
    (hd : InstSocleSpec I d) (hs : d.1.s = d.2.s) : (quotInst I d).Valid := by
  obtain ⟨θ, hθ⟩ := hI.theta
  obtain ⟨θ', hθ'⟩ := hI.theta'
  obtain ⟨S, S'⟩ := hd _ θ θ' hθ hθ'
  have hgens := hI.base.gens.1
  obtain ⟨hwf, θV, hθV⟩ := S.quot hI.base.prime hgens rfl
  obtain ⟨hwf', θ'V, hθ'V⟩ := S'.quot hI.base.prime hgens (k := I.a - d.1.s) (by rw [hs])
  have hlen := S.2.2.2.2.1
  have hlen' := S'.2.2.2.2.1
  have heq : quotInst I d = withData I (I.a - d.1.s) d.1.θV d.2.θV := by
    have e1 := cleanList_eq_of_wf (I := withData I (I.a - d.1.s) d.1.θV d.2.θV) hlen hwf
    have e2 := cleanList_eq_of_wf (I := withData I (I.a - d.1.s) d.1.θV d.2.θV) hlen' hwf'
    rw [quotInst_eq, cleanInst]
    simp only [withData] at e1 e2 ⊢
    rw [e1, e2]
  rw [heq]
  have hp1 : 1 ≤ I.base.p := hI.base.prime.one_lt.le
  exact
    { base := hI.base
      wf := fun M hM => (List.mem_append.1 hM).elim (hwf M) (hwf' M)
      theta_len := ⟨hlen, hlen'⟩
      theta := ⟨θV, hθV⟩
      theta' := ⟨θ'V, hθ'V⟩
      budget := le_trans (Nat.pow_le_pow_right hp1 (Nat.sub_le _ _)) hI.budget }

/-- **Different socle dimensions leave no compatible pair** (`group:finding-the-socle`). -/
theorem spec_none_of_ne {I : ModuleCompatInst} {d : SocleOut × SocleOut} (hI : I.Valid)
    (hd : InstSocleSpec I d) (hs : d.1.s ≠ d.2.s) : I.Spec none := by
  intro hQ θ θ' β hθ hθ' _
  have := Fact.mk hI.base.prime
  let := hQ.group
  rintro ⟨α, g⟩ - ⟨hg, hc⟩
  obtain ⟨S, S'⟩ := hd hQ θ θ' hθ hθ'
  apply hs
  rw [← S.finrank hI.base.prime, ← S'.finrank hI.base.prime]
  set σ := β ⟨g, hg⟩
  have hinv : (α⁻¹).val * α.val = 1 := by simp
  have hinv' : α.val * (α⁻¹).val = 1 := by simp
  refine finrank_socle_eq (A := α.val) (B := (α⁻¹).val) (σ := σ) (τ := σ.symm) hinv hinv'
    σ.surjective σ.symm.surjective hc (fun q => ?_)
  have h := hc (σ.symm q)
  rw [MulEquiv.apply_symm_apply] at h
  calc (α⁻¹).val * θ' q = (α⁻¹).val * θ' q * α.val * (α⁻¹).val := by
        rw [Matrix.mul_assoc _ α.val, hinv', Matrix.mul_one]
    _ = (α⁻¹).val * (α.val * θ (σ.symm q)) * (α⁻¹).val := by
        rw [h, Matrix.mul_assoc _ (θ' q)]
    _ = θ (σ.symm q) * (α⁻¹).val := by
        rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- When the socles fill the modules, both modules are sums of simple modules. -/
theorem semisimple_of_le {I : ModuleCompatInst} {d : SocleOut × SocleOut} (hp : I.base.p.Prime)
    (hd : InstSocleSpec I d) (hs : d.1.s = d.2.s) (ha : I.a ≤ d.1.s) : Semisimple I := by
  intro hQ θ θ' hθ hθ'
  have := Fact.mk hp
  obtain ⟨S, S'⟩ := hd hQ θ θ' hθ hθ'
  obtain ⟨-, hP, hsa, hcol, -⟩ := S
  obtain ⟨-, hP', hsa', hcol', -⟩ := S'
  have e1 : d.1.s = I.a := le_antisymm hsa ha
  have e2 : d.2.s = I.a := hs ▸ e1
  rw [e1] at hcol
  rw [e2] at hcol'
  exact ⟨hcol ▸ colSpan_top hP, hcol' ▸ colSpan_top hP'⟩

/-- On a nonzero module the socle has positive dimension. -/
theorem socle_s_ne_zero {I : ModuleCompatInst} {d : SocleOut × SocleOut} (hI : I.Valid)
    (hd : InstSocleSpec I d) (ha : 0 < I.a) : d.1.s ≠ 0 := by
  obtain ⟨θ, hθ⟩ := hI.theta
  obtain ⟨θ', hθ'⟩ := hI.theta'
  obtain ⟨S, -⟩ := hd _ θ θ' hθ hθ'
  have := Fact.mk hI.base.prime
  let := hI.base.table.group
  intro h0
  obtain ⟨-, -, -, hcol, -⟩ := S
  rw [h0, colSpan_zero] at hcol
  exact socle_ne_bot θ ha hcol.symm

end Instances

end GroupIso.GroupIsoSec.ModAlg
