import GroupIso.GroupIsoSec.ModuleTransport.Elim

/-!
# Multiplicities of simple summands are intrinsic

`group:matching-sums-simple-modules`, in the proof of `group:module-transport`: "This multiplicity is intrinsic since
`dim Hom_Q(S, M) = m_S dim End_Q(S)`."

Two modules `θ₁, θ₂` on `K^a`, with decompositions into simple summands given by projections `e`
(for `θ₁`) and `f` (for `θ₂`). `Rel i j` says that the `i`-th summand of the first is isomorphic
to the `j`-th summand of the second.

* `schur_pair`: a nonzero map between simple summands of two modules has an inverse map;
* `finrank_homTo`: `dim Hom(S_i, M₂) = #{j : S_i ≅ T_j} · dim End(S_i)`;
* `card_rel_eq`: if `M₁ ≅ M₂`, then `#{j : S_i ≅ T_j} = #{l : S_i ≅ S_l}`.
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Module

variable {K : Type*} [Field K] {G : Type*} [Monoid G] {a : ℕ}

/-- The maps from the summand of `E` (for `θ₁`) to the summand of `F` (for `θ₂`). -/
def HomP (θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) K) (E F : Matrix (Fin a) (Fin a) K) :
    Submodule K (Matrix (Fin a) (Fin a) K) where
  carrier := {X | F * X * E = X ∧ ∀ q, X * θ₁ q = θ₂ q * X}
  add_mem' := fun {X Y} hX hY => ⟨by rw [Matrix.mul_add, Matrix.add_mul, hX.1, hY.1],
    fun q => by rw [Matrix.add_mul, Matrix.mul_add, hX.2 q, hY.2 q]⟩
  zero_mem' := ⟨by simp, fun q => by simp⟩
  smul_mem' := fun c X hX => ⟨by rw [Matrix.mul_smul, Matrix.smul_mul, hX.1],
    fun q => by rw [Matrix.smul_mul, Matrix.mul_smul, hX.2 q]⟩

/-- A projection onto a simple summand of `θ`. -/
structure SimpleProj (θ : G →* Matrix (Fin a) (Fin a) K) (E : Matrix (Fin a) (Fin a) K) :
    Prop where
  idem : E * E = E
  comm : ∀ q, E * θ q = θ q * E
  simple : IsSimpleSub θ (LinearMap.range (Matrix.toLin' E))

theorem Idem.simpleProj {θ : G →* Matrix (Fin a) (Fin a) K} {n : ℕ}
    {e : Fin n → Matrix (Fin a) (Fin a) K} (he : Idem θ e) (i : Fin n) : SimpleProj θ (e i) :=
  ⟨he.idem i, he.comm i, he.simple i⟩

theorem SimpleProj.ne_zero {θ : G →* Matrix (Fin a) (Fin a) K} {E : Matrix (Fin a) (Fin a) K}
    (h : SimpleProj θ E) : E ≠ 0 := by
  intro h0
  apply h.simple.2.1
  rw [h0, map_zero, LinearMap.range_zero]

/-- **Schur's lemma** between simple summands of two modules. -/
theorem schur_pair {θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) K} {E F : Matrix (Fin a) (Fin a) K}
    (hE : SimpleProj θ₁ E) (hF : SimpleProj θ₂ F) {X : Matrix (Fin a) (Fin a) K}
    (hX : X ∈ HomP θ₁ θ₂ E F) (h0 : X ≠ 0) :
    ∃ Y ∈ HomP θ₂ θ₁ F E, Y * X = E ∧ X * Y = F := by
  set Si := LinearMap.range (Matrix.toLin' E)
  set Sj := LinearMap.range (Matrix.toLin' F)
  have hei : ∀ v, E *ᵥ (E *ᵥ v) = E *ᵥ v := fun v => by rw [Matrix.mulVec_mulVec, hE.idem]
  have hej : ∀ v, F *ᵥ (F *ᵥ v) = F *ᵥ v := fun v => by rw [Matrix.mulVec_mulVec, hF.idem]
  have hXi : X * E = X := by
    rw [← hX.1, Matrix.mul_assoc, hE.idem]
  have hjX : F * X = X := by
    rw [← hX.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF.idem]
  have memSi : ∀ v, v ∈ Si ↔ E *ᵥ v = v := fun v => ⟨fun ⟨w, hw⟩ => by
    rw [← hw, Matrix.toLin'_apply, hei], fun h => ⟨v, by rw [Matrix.toLin'_apply, h]⟩⟩
  have memSj : ∀ v, v ∈ Sj ↔ F *ᵥ v = v := fun v => ⟨fun ⟨w, hw⟩ => by
    rw [← hw, Matrix.toLin'_apply, hej], fun h => ⟨v, by rw [Matrix.toLin'_apply, h]⟩⟩
  have hXSj : ∀ v, X *ᵥ v ∈ Sj := fun v => (memSj _).2 (by rw [Matrix.mulVec_mulVec, hjX])
  have hinj : ∀ v ∈ Si, X *ᵥ v = 0 → v = 0 := by
    let W : Submodule K (Fin a → K) := Si ⊓ LinearMap.ker (Matrix.toLin' X)
    have hW : Invariant θ₁ W := by
      intro q v ⟨hv1, hv2⟩
      have hv2' : X *ᵥ v = 0 := hv2
      refine ⟨(memSi _).2 ?_, ?_⟩
      · rw [Matrix.mulVec_mulVec, hE.comm q, ← Matrix.mulVec_mulVec, (memSi v).1 hv1]
      · change X *ᵥ (θ₁ q *ᵥ v) = 0
        rw [Matrix.mulVec_mulVec, hX.2 q, ← Matrix.mulVec_mulVec, hv2', Matrix.mulVec_zero]
    rcases hE.simple.2.2 W hW inf_le_left with h | h
    · intro v hv hXv
      have : v ∈ W := ⟨hv, hXv⟩
      rw [h] at this
      exact (Submodule.mem_bot K).1 this
    · exfalso
      apply h0
      have hz : X * E = 0 := matrix_eq_of_mulVec fun v => by
        have hv : E *ᵥ v ∈ W := by rw [h]; exact ⟨v, rfl⟩
        have : X *ᵥ (E *ᵥ v) = 0 := hv.2
        rw [← Matrix.mulVec_mulVec, this, Matrix.zero_mulVec]
      rw [← hXi, hz]
  have hsurj : ∀ w ∈ Sj, ∃ v ∈ Si, X *ᵥ v = w := by
    let R : Submodule K (Fin a → K) := LinearMap.range (Matrix.toLin' X)
    have hR : Invariant θ₂ R := by
      intro q v ⟨u, hu⟩
      refine ⟨θ₁ q *ᵥ u, ?_⟩
      rw [Matrix.toLin'_apply] at hu ⊢
      rw [Matrix.mulVec_mulVec, hX.2 q, ← Matrix.mulVec_mulVec, hu]
    have hRle : R ≤ Sj := by
      rintro _ ⟨u, rfl⟩
      rw [Matrix.toLin'_apply]
      exact hXSj u
    rcases hF.simple.2.2 R hR hRle with h | h
    · exfalso
      apply h0
      exact matrix_eq_of_mulVec fun v => by
        have : X *ᵥ v ∈ R := ⟨v, rfl⟩
        rw [h, Submodule.mem_bot] at this
        rw [this, Matrix.zero_mulVec]
    · intro w hw
      have hw' : w ∈ R := by rw [h]; exact hw
      obtain ⟨u, hu⟩ := hw'
      refine ⟨E *ᵥ u, ⟨u, rfl⟩, ?_⟩
      rw [Matrix.mulVec_mulVec, hXi, ← hu, Matrix.toLin'_apply]
  let f : Si →ₗ[K] Sj :=
    { toFun := fun v => ⟨X *ᵥ (v : Fin a → K), hXSj _⟩
      map_add' := fun v w => Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun c v => Subtype.ext (by simp [Matrix.mulVec_smul]) }
  have hbij : Function.Bijective f := by
    constructor
    · intro v w hvw
      have := congrArg Subtype.val hvw
      have h2 := hinj ((v : Fin a → K) - w) (Submodule.sub_mem _ v.2 w.2) (by
        rw [Matrix.mulVec_sub]
        exact sub_eq_zero.2 this)
      exact Subtype.ext (sub_eq_zero.1 h2)
    · intro w
      obtain ⟨v, hv, hXv⟩ := hsurj w w.2
      exact ⟨⟨v, hv⟩, Subtype.ext hXv⟩
  let φ : Si ≃ₗ[K] Sj := LinearEquiv.ofBijective f hbij
  have hφ : ∀ v : Si, ((φ v : Sj) : Fin a → K) = X *ᵥ (v : Fin a → K) := fun v => rfl
  have hφsymm : ∀ w : Sj, X *ᵥ ((φ.symm w : Si) : Fin a → K) = w := fun w => by
    rw [← hφ, LinearEquiv.apply_symm_apply]
  let pj : (Fin a → K) →ₗ[K] Sj := LinearMap.codRestrict Sj (Matrix.toLin' F) (fun v => ⟨v, rfl⟩)
  have hpj : ∀ v, ((pj v : Sj) : Fin a → K) = F *ᵥ v := fun v => rfl
  let Ylin : (Fin a → K) →ₗ[K] (Fin a → K) := Si.subtype ∘ₗ (φ.symm : Sj →ₗ[K] Si) ∘ₗ pj
  set Y := LinearMap.toMatrix' Ylin
  have hYv : ∀ v, Y *ᵥ v = ((φ.symm (pj v) : Si) : Fin a → K) := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  refine ⟨Y, ⟨matrix_eq_of_mulVec fun v => ?_, fun q => matrix_eq_of_mulVec fun v => ?_⟩,
    matrix_eq_of_mulVec fun v => ?_, matrix_eq_of_mulVec fun v => ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hYv, hYv]
    have h1 : pj (F *ᵥ v) = pj v := Subtype.ext (by rw [hpj, hpj, hej])
    rw [h1]
    exact (memSi _).1 (φ.symm (pj v)).2
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hYv, hYv]
    have hθSi : θ₁ q *ᵥ ((φ.symm (pj v) : Si) : Fin a → K) ∈ Si := by
      rw [memSi, Matrix.mulVec_mulVec, hE.comm q, ← Matrix.mulVec_mulVec,
        (memSi _).1 (φ.symm (pj v)).2]
    have key : φ.symm (pj (θ₂ q *ᵥ v)) = ⟨_, hθSi⟩ := by
      apply φ.injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      show F *ᵥ (θ₂ q *ᵥ v) = X *ᵥ (θ₁ q *ᵥ ((φ.symm (pj v) : Si) : Fin a → K))
      have e1 : X *ᵥ (θ₁ q *ᵥ ((φ.symm (pj v) : Si) : Fin a → K)) = θ₂ q *ᵥ (F *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, hX.2 q, ← Matrix.mulVec_mulVec, hφsymm, hpj]
      have e2 : F *ᵥ (θ₂ q *ᵥ v) = θ₂ q *ᵥ (F *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hF.comm q]
      rw [e1, e2]
    rw [key]
  · rw [← Matrix.mulVec_mulVec, hYv]
    have h1 : pj (X *ᵥ v) = φ ⟨E *ᵥ v, ⟨v, rfl⟩⟩ := by
      apply Subtype.ext
      rw [hpj, hφ, Matrix.mulVec_mulVec, hjX, Matrix.mulVec_mulVec, hXi]
    rw [h1, LinearEquiv.symm_apply_apply]
  · rw [← Matrix.mulVec_mulVec, hYv, hφsymm, hpj]

/-- The two summands are isomorphic. -/
def IsoSum (θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) K) (E F : Matrix (Fin a) (Fin a) K) : Prop :=
  ∃ X ∈ HomP θ₁ θ₂ E F, X ≠ 0

open Classical in
/-- `dim Hom(S, T) = dim End(S)` if `S ≅ T`, and `0` otherwise. -/
theorem finrank_homP {θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) K} {E F : Matrix (Fin a) (Fin a) K}
    (hE : SimpleProj θ₁ E) (hF : SimpleProj θ₂ F) :
    finrank K (HomP θ₁ θ₂ E F) = if IsoSum θ₁ θ₂ E F then finrank K (HomP θ₁ θ₁ E E) else 0 := by
  split_ifs with h
  · obtain ⟨X₀, hX₀, h0⟩ := h
    obtain ⟨Y₀, hY₀, hYX, hXY⟩ := schur_pair hE hF hX₀ h0
    have hX₀E : X₀ * E = X₀ := by rw [← hX₀.1, Matrix.mul_assoc, hE.idem]
    have hFX₀ : F * X₀ = X₀ := by rw [← hX₀.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF.idem]
    have hY₀F : Y₀ * F = Y₀ := by rw [← hY₀.1, Matrix.mul_assoc, hF.idem]
    have hEY₀ : E * Y₀ = Y₀ := by rw [← hY₀.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE.idem]
    let L : HomP θ₁ θ₁ E E ≃ₗ[K] HomP θ₁ θ₂ E F :=
      { toFun := fun Z => ⟨X₀ * Z, by
          refine ⟨?_, fun q => ?_⟩
          · have hZE : Z.val * E = Z.val := by rw [← Z.2.1, Matrix.mul_assoc, hE.idem]
            simp only [Matrix.mul_assoc]
            rw [hZE, ← Matrix.mul_assoc, hFX₀]
          · rw [Matrix.mul_assoc, Z.2.2 q, ← Matrix.mul_assoc, hX₀.2 q, Matrix.mul_assoc]⟩
        invFun := fun W => ⟨Y₀ * W, by
          refine ⟨?_, fun q => ?_⟩
          · have hWE : W.val * E = W.val := by rw [← W.2.1, Matrix.mul_assoc, hE.idem]
            simp only [Matrix.mul_assoc]
            rw [hWE, ← Matrix.mul_assoc, hEY₀]
          · rw [Matrix.mul_assoc, W.2.2 q, ← Matrix.mul_assoc, hY₀.2 q, Matrix.mul_assoc]⟩
        map_add' := fun Z W => Subtype.ext (by simp [Matrix.mul_add])
        map_smul' := fun c Z => Subtype.ext (by simp)
        left_inv := fun Z => Subtype.ext (by
          show Y₀ * (X₀ * Z.val) = Z.val
          rw [← Matrix.mul_assoc, hYX, ← Z.2.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE.idem])
        right_inv := fun W => Subtype.ext (by
          show X₀ * (Y₀ * W.val) = W.val
          rw [← Matrix.mul_assoc, hXY, ← W.2.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF.idem]) }
    exact L.finrank_eq.symm
  · have : HomP θ₁ θ₂ E F = ⊥ := by
      rw [eq_bot_iff]
      intro X hX
      by_contra h0
      exact h ⟨X, hX, by simpa using h0⟩
    rw [this, finrank_bot]

/-- The maps from the summand of `E` (for `θ₁`) to the module `θ₂`. -/
def HomTo (θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) K) (E : Matrix (Fin a) (Fin a) K) :
    Submodule K (Matrix (Fin a) (Fin a) K) where
  carrier := {X | X * E = X ∧ ∀ q, X * θ₁ q = θ₂ q * X}
  add_mem' := fun {X Y} hX hY => ⟨by rw [Matrix.add_mul, hX.1, hY.1],
    fun q => by rw [Matrix.add_mul, Matrix.mul_add, hX.2 q, hY.2 q]⟩
  zero_mem' := ⟨by simp, fun q => by simp⟩
  smul_mem' := fun c X hX => ⟨by rw [Matrix.smul_mul, hX.1],
    fun q => by rw [Matrix.smul_mul, Matrix.mul_smul, hX.2 q]⟩

open Classical in
/-- **`dim Hom(S, M₂) = #{j : S ≅ T_j} · dim End(S)`** (`group:matching-sums-simple-modules`). -/
theorem finrank_homTo {θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) K} {E : Matrix (Fin a) (Fin a) K}
    (hE : SimpleProj θ₁ E) {n : ℕ} {f : Fin n → Matrix (Fin a) (Fin a) K} (hf : Idem θ₂ f) :
    finrank K (HomTo θ₁ θ₂ E) =
      (Finset.univ.filter fun j => IsoSum θ₁ θ₂ E (f j)).card * finrank K (HomP θ₁ θ₁ E E) := by
  let L : HomTo θ₁ θ₂ E ≃ₗ[K] ((j : Fin n) → HomP θ₁ θ₂ E (f j)) :=
    { toFun := fun X j => ⟨f j * X.val, by
        refine ⟨?_, fun q => ?_⟩
        · simp only [Matrix.mul_assoc]; rw [X.2.1, ← Matrix.mul_assoc, hf.idem]
        · rw [Matrix.mul_assoc, X.2.2 q, ← Matrix.mul_assoc, hf.comm j q, Matrix.mul_assoc]⟩
      invFun := fun Y => ⟨∑ j, (Y j).val, by
        refine ⟨?_, fun q => ?_⟩
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← (Y j).2.1]
          simp only [Matrix.mul_assoc, hE.idem]
        · rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => (Y j).2.2 q⟩
      map_add' := fun X Y => by ext1 j; exact Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun c X => by ext1 j; exact Subtype.ext (Matrix.mul_smul _ _ _)
      left_inv := fun X => Subtype.ext (by
        show ∑ j, f j * X.val = X.val
        rw [← Finset.sum_mul, hf.sum, Matrix.one_mul])
      right_inv := fun Y => by
        ext1 k
        apply Subtype.ext
        show f k * ∑ j, (Y j).val = (Y k).val
        rw [Finset.mul_sum, Finset.sum_eq_single k]
        · rw [← (Y k).2.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hf.idem]
        · intro j _ hjk
          rw [← (Y j).2.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hf.orth (Ne.symm hjk)]
          simp
        · simp }
  rw [L.finrank_eq, Module.finrank_pi_fintype]
  simp only [fun j => finrank_homP hE (hf.simpleProj j)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]

open Classical in
/-- **Multiplicities are intrinsic** (`group:matching-sums-simple-modules`): if the modules are isomorphic, the
`i`-th summand of the first occurs as often among the summands of the second as among those of
the first. -/
theorem card_iso_eq {θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) K} {n₁ n₂ : ℕ}
    {e : Fin n₁ → Matrix (Fin a) (Fin a) K} {f : Fin n₂ → Matrix (Fin a) (Fin a) K}
    (he : Idem θ₁ e) (hf : Idem θ₂ f) (α₀ : GL (Fin a) K) (hα₀ : ∀ q, α₀.val * θ₁ q = θ₂ q * α₀.val)
    (i : Fin n₁) :
    (Finset.univ.filter fun j => IsoSum θ₁ θ₂ (e i) (f j)).card =
      (Finset.univ.filter fun l => IsoSum θ₁ θ₁ (e i) (e l)).card := by
  have h1 := finrank_homTo (he.simpleProj i) hf
  have h2 := finrank_homTo (he.simpleProj i) he
  have hinv1 : (α₀⁻¹).val * α₀.val = 1 := by simp
  have hinv2 : α₀.val * (α₀⁻¹).val = 1 := by simp
  have hβ : ∀ q, (α₀⁻¹).val * θ₂ q = θ₁ q * (α₀⁻¹).val := fun q => by
    calc (α₀⁻¹).val * θ₂ q = (α₀⁻¹).val * θ₂ q * α₀.val * (α₀⁻¹).val := by
          simp only [Matrix.mul_assoc, hinv2, Matrix.mul_one]
      _ = (α₀⁻¹).val * (α₀.val * θ₁ q) * (α₀⁻¹).val := by
          rw [Matrix.mul_assoc ((α₀⁻¹).val) (θ₂ q) α₀.val, ← hα₀ q]
      _ = θ₁ q * (α₀⁻¹).val := by rw [← Matrix.mul_assoc, hinv1, Matrix.one_mul]
  let L : HomTo θ₁ θ₂ (e i) ≃ₗ[K] HomTo θ₁ θ₁ (e i) :=
    { toFun := fun X => ⟨(α₀⁻¹).val * X.val, by
        refine ⟨by rw [Matrix.mul_assoc, X.2.1], fun q => ?_⟩
        rw [Matrix.mul_assoc, X.2.2 q, ← Matrix.mul_assoc, hβ q, Matrix.mul_assoc]⟩
      invFun := fun X => ⟨α₀.val * X.val, by
        refine ⟨by rw [Matrix.mul_assoc, X.2.1], fun q => ?_⟩
        rw [Matrix.mul_assoc, X.2.2 q, ← Matrix.mul_assoc, hα₀ q, Matrix.mul_assoc]⟩
      map_add' := fun X Y => Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' := fun c X => Subtype.ext (Matrix.mul_smul _ _ _)
      left_inv := fun X => Subtype.ext (by
        show α₀.val * ((α₀⁻¹).val * X.val) = X.val
        rw [← Matrix.mul_assoc, hinv2, Matrix.one_mul])
      right_inv := fun X => Subtype.ext (by
        show (α₀⁻¹).val * (α₀.val * X.val) = X.val
        rw [← Matrix.mul_assoc, hinv1, Matrix.one_mul]) }
  have heq := L.finrank_eq
  rw [h1, h2] at heq
  have hpos : 0 < finrank K (HomP θ₁ θ₁ (e i) (e i)) := by
    refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨e i, ⟨by rw [he.idem, he.idem], he.comm i⟩⟩,
      fun h => he.ne_zero i (Subtype.ext_iff.1 h)⟩
  exact Nat.eq_of_mul_eq_mul_right hpos heq

/-- Two summands isomorphic to the same summand are isomorphic. -/
theorem isoSum_trans {θ₁ θ₂ : G →* Matrix (Fin a) (Fin a) K} {E E' F : Matrix (Fin a) (Fin a) K}
    (hE : SimpleProj θ₁ E) (hE' : SimpleProj θ₁ E') (hF : SimpleProj θ₂ F) (h : IsoSum θ₁ θ₂ E F)
    (h' : IsoSum θ₁ θ₂ E' F) : IsoSum θ₁ θ₁ E E' := by
  obtain ⟨X, hX, hX0⟩ := h
  obtain ⟨X', hX', hX'0⟩ := h'
  obtain ⟨Y', hY', -, hXY'⟩ := schur_pair hE' hF hX' hX'0
  refine ⟨Y' * X, ⟨?_, fun q => ?_⟩, fun h0 => hX0 ?_⟩
  · have hE'Y : E' * Y' = Y' := by
      rw [← hY'.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hE'.idem]
    have hXE : X * E = X := by rw [← hX.1, Matrix.mul_assoc, hE.idem]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hXE, ← Matrix.mul_assoc, hE'Y]
  · rw [Matrix.mul_assoc, hX.2 q, ← Matrix.mul_assoc, hY'.2 q, Matrix.mul_assoc]
  · have hFX : F * X = X := by rw [← hX.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF.idem]
    rw [← hFX, ← hXY', Matrix.mul_assoc, h0, Matrix.mul_zero]

end GroupIso.GroupIsoSec.ModAlg
