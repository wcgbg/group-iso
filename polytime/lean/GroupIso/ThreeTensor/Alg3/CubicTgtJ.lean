import GroupIso.ThreeTensor.Alg3.CubicTgtRep

/-!
# The cubic targets of `cubic:detection`: the pairing submodule

`tensor:defining-fields-prime-field-pairing-coordinates` ("the resulting `im φ` is exactly its prime-field `J(T)`"): the denominator
of a target is spanned by the insertions `e_a^* ⊗ β` of the invariant forms, so it is the image
`pairingImage` of the insertion map (`tgt_Psp_eq`), and it is invariant under `Ĥ`
(`tgt_image_invariant`; `tensor:pairing-submodule`, "the insertion maps are `D`-equivariant").
-/

namespace GroupIso.W4Cubic

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.GroupIsoSec.CohomAlg2
open GroupIso.GroupIsoSec.CohomAlg (vv vv_fin)

variable {y : HeadInst} {τ : Trip}

theorem tgt_D : (tgtInst y τ).base.D = dimT (tdims y.natDims τ) := by
  simp [QTMTInst.D, shapeDim, compDim, dimT, tgtInst, QTMTInst.d]

/-! ### The insertion vectors -/

section Ins

variable {p : ℕ} [Fact p.Prime]

theorem decVec_insVec (ds : List ℕ) (i a₀ : ℕ) (β : FMat) (D : ℕ) (hD : D = dimT ds) :
    decVec (decFp p) D (insVec p ds i a₀ β) =
      triCoord (dd ds 1) (dd ds 2) D fun a b c =>
        if i = 0 then (if a = a₀ then entry p β b c else 0)
        else if i = 1 then (if b = a₀ then entry p β a c else 0)
        else (if c = a₀ then entry p β a b else 0) := by
  subst hD
  funext t
  simp only [decVec, insVec, triCoord]
  rw [getD_map_range _ _ t.2, decFp_singleton]
  simp only [insEnt, tA, tB, tC, dd]
  by_cases h0 : i = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte]
    simp [entry, elt, decFp]
  · by_cases h1 : i = 1
    · subst h1
      simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, one_ne_zero]
      simp [entry, elt, decFp]
    · have h0' : (i == 0) = false := by simpa using h0
      have h1' : (i == 1) = false := by simpa using h1
      simp only [h0', h1', Bool.false_eq_true, ↓reduceIte, h0, h1]
      simp [entry, elt, decFp]

end Ins

theorem mem_insVecs {p : ℕ} {ds : List ℕ} {fs : List (List FMat)} {v : FVec} :
    v ∈ insVecs p ds fs ↔ ∃ i < 3, ∃ a < ds.getD i 0, ∃ β ∈ fs.getD i [], v = insVec p ds i a β := by
  simp only [insVecs, insAt, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, a, ha, β, hβ, rfl⟩
    exact ⟨i, hi, a, ha, β, hβ, rfl⟩
  · rintro ⟨i, hi, a, ha, β, hβ, rfl⟩
    exact ⟨i, hi, a, ha, β, hβ, rfl⟩

theorem tgt_decVec_insVec (hy : y.Valid) (i a₀ : ℕ) (β : FMat) :
    decVec (decFp (tgtInst y τ).p) (tgtInst y τ).base.D (insVec y.p (tdims y.natDims τ) i a₀ β) =
      triCoord ((tgtInst y τ).d 1) ((tgtInst y τ).d 2) (tgtInst y τ).base.D fun a b c =>
        if i = 0 then (if a = a₀ then entry (tgtInst y τ).p β b c else 0)
        else if i = 1 then (if b = a₀ then entry (tgtInst y τ).p β a c else 0)
        else (if c = a₀ then entry (tgtInst y τ).p β a b else 0) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  exact decVec_insVec (p := y.p) _ i a₀ β _ tgt_D

/-- **The denominator of a target is the image of the insertion map** (`tensor:defining-fields-prime-field-pairing-coordinates`). -/
theorem tgt_Psp_eq (hy : y.Valid) :
    (tgtInst y τ).base.Psp (decFp (tgtInst y τ).p) = (tgtInst y τ).pairingImage := by
  have : Fact (tgtInst y τ).p.Prime := ⟨hy.base.1⟩
  rw [QTMTInst.Psp, spanVecs, PairingInst.pairingImage]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi, a, ha, β, hβ, rfl⟩ := mem_insVecs.1 hv
    rw [tgt_decVec_insVec hy i a β]
    interval_cases i
    · exact Or.inl (Or.inl ⟨a, ha, β, hβ, by simp⟩)
    · exact Or.inl (Or.inr ⟨a, ha, β, hβ, by simp⟩)
    · exact Or.inr ⟨a, ha, β, hβ, by simp⟩
  · rintro ((⟨a, ha, β, hβ, rfl⟩ | ⟨a, ha, β, hβ, rfl⟩) | ⟨a, ha, β, hβ, rfl⟩)
    · refine ⟨insVec y.p (tdims y.natDims τ) 0 a β,
        mem_insVecs.2 ⟨0, by norm_num, a, ha, β, hβ, rfl⟩, ?_⟩
      rw [tgt_decVec_insVec hy 0 a β]
      simp
    · refine ⟨insVec y.p (tdims y.natDims τ) 1 a β,
        mem_insVecs.2 ⟨1, by norm_num, a, ha, β, hβ, rfl⟩, ?_⟩
      rw [tgt_decVec_insVec hy 1 a β]
      simp
    · refine ⟨insVec y.p (tdims y.natDims τ) 2 a β,
        mem_insVecs.2 ⟨2, by norm_num, a, ha, β, hβ, rfl⟩, ?_⟩
      rw [tgt_decVec_insVec hy 2 a β]
      simp

/-! ### Invariance -/

section Arr

variable {K : Type*} [CommRing K] {d₀ d₁ d₂ : ℕ}

theorem tensorAct_ins₀ (F₀ : Matrix (Fin d₀) (Fin d₀) K) (F₁ : Matrix (Fin d₁) (Fin d₁) K)
    (F₂ : Matrix (Fin d₂) (Fin d₂) K) (B : Matrix (Fin d₁) (Fin d₂) K) (a₀ : Fin d₀)
    (hB : F₁ * B * F₂ᵀ = B) :
    tensorAct F₀ F₁ F₂ (fun a b c => if a = a₀ then B b c else 0) =
      fun a b c => F₀ a a₀ * B b c := by
  funext a b c
  simp only [tensorAct]
  rw [Finset.sum_eq_single a₀ (fun a' _ h => by simp [h]) (by simp)]
  conv_rhs => rw [← hB]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul,
    ↓reduceIte]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem tensorAct_ins₁ (F₀ : Matrix (Fin d₀) (Fin d₀) K) (F₁ : Matrix (Fin d₁) (Fin d₁) K)
    (F₂ : Matrix (Fin d₂) (Fin d₂) K) (B : Matrix (Fin d₀) (Fin d₂) K) (b₀ : Fin d₁)
    (hB : F₀ * B * F₂ᵀ = B) :
    tensorAct F₀ F₁ F₂ (fun a b c => if b = b₀ then B a c else 0) =
      fun a b c => F₁ b b₀ * B a c := by
  funext a b c
  simp only [tensorAct]
  have e : ∀ a' : Fin d₀, (∑ b' : Fin d₁, ∑ c' : Fin d₂,
      F₀ a a' * F₁ b b' * F₂ c c' * (if b' = b₀ then B a' c' else 0)) =
      ∑ c' : Fin d₂, F₀ a a' * F₁ b b₀ * F₂ c c' * B a' c' := by
    intro a'
    rw [Finset.sum_eq_single b₀ (fun b' _ h => by simp [h]) (by simp)]
    simp
  simp_rw [e]
  conv_rhs => rw [← hB]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem tensorAct_ins₂ (F₀ : Matrix (Fin d₀) (Fin d₀) K) (F₁ : Matrix (Fin d₁) (Fin d₁) K)
    (F₂ : Matrix (Fin d₂) (Fin d₂) K) (B : Matrix (Fin d₀) (Fin d₁) K) (c₀ : Fin d₂)
    (hB : F₀ * B * F₁ᵀ = B) :
    tensorAct F₀ F₁ F₂ (fun a b c => if c = c₀ then B a b else 0) =
      fun a b c => F₂ c c₀ * B a b := by
  funext a b c
  simp only [tensorAct]
  have e : ∀ (a' : Fin d₀) (b' : Fin d₁), (∑ c' : Fin d₂,
      F₀ a a' * F₁ b b' * F₂ c c' * (if c' = c₀ then B a' b' else 0)) =
      F₀ a a' * F₁ b b' * F₂ c c₀ * B a' b' := by
    intro a' b'
    rw [Finset.sum_eq_single c₀ (fun c' _ h => by simp [h]) (by simp)]
    simp
  simp_rw [e]
  conv_rhs => rw [← hB]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

end Arr

theorem triCoord_tIdxE {K : Type*} (d : ℕ → ℕ) (t : ℕ → ℕ → ℕ → K) (a : Fin (d 0))
    (b : Fin (d 1)) (c : Fin (d 2)) :
    triCoord (d 1) (d 2) (shapeDim d pshape) t (tIdxE d (a, b, c)) = t a b c := by
  simp only [triCoord]
  rw [tIdxE_val]
  have hb := b.2
  have hc := c.2
  have h1 : (c : ℕ) + d 2 * b < d 1 * d 2 := by
    calc (c : ℕ) + d 2 * b < d 2 + d 2 * b := by omega
      _ = d 2 * (b + 1) := by ring
      _ ≤ d 2 * d 1 := Nat.mul_le_mul_left _ hb
      _ = d 1 * d 2 := by ring
  have hk : (c : ℕ) + d 2 * (b + d 1 * a) = (c + d 2 * b) + (d 1 * d 2) * a := by ring
  congr 1
  · rw [hk, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h1, zero_add]
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem contra_form {K : Type*} [Field K] {H : Type*} [Group H] {r c : ℕ}
    (ρ₁ : H →* Matrix (Fin r) (Fin r) K) (ρ₂ : H →* Matrix (Fin c) (Fin c) K)
    (B : Matrix (Fin r) (Fin c) K) (h : H) (hB : (ρ₁ h⁻¹)ᵀ * B * ρ₂ h⁻¹ = B) :
    ((ρ₁ h)⁻¹)ᵀ * B * (((ρ₂ h)⁻¹)ᵀ)ᵀ = B := by
  rw [Matrix.transpose_transpose, rho_inv_eq, rho_inv_eq]
  exact hB

theorem mem_image_sum {I : PairingInst} {n : ℕ} (f : Fin n → Fin I.base.D → ZMod I.p)
    (c : Fin n → ZMod I.p) (hf : ∀ a, f a ∈ I.pairingImage) :
    (∑ a, c a • f a) ∈ I.pairingImage :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hf a)

section Inv

variable [hpT : Fact (tgtInst y τ).p.Prime]
  {ρ : (i : ℕ) → (tgtInst y τ).base.H →*
    Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod (tgtInst y τ).p)}
  (h : (tgtInst y τ).base.H)

/-- The contragredient matrix of `h` on the argument `i`. -/
noncomputable def cmat (i : ℕ) :
    Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod (tgtInst y τ).p) :=
  ((ρ i h)⁻¹)ᵀ

theorem tgt_L_tIdxE (w : Fin (tgtInst y τ).base.D → ZMod (tgtInst y τ).p)
    (a : Fin ((tgtInst y τ).base.d 0)) (b : Fin ((tgtInst y τ).base.d 1))
    (c : Fin ((tgtInst y τ).base.d 2)) :
    ((tgtInst y τ).base.L ρ h *ᵥ w) (tIdxE (tgtInst y τ).base.d (a, b, c)) =
      tensorAct (cmat (ρ := ρ) h 0) (cmat (ρ := ρ) h 1) (cmat (ρ := ρ) h 2)
        (fun a b c => w (tIdxE (tgtInst y τ).base.d (a, b, c))) a b c := by
  have := shapeMat_pshape_mulVec (tgtInst y τ).base.d (tgtInst y τ).base.field.p
    (fun i => ρ i h) w (a, b, c)
  rw [factorMat_dual, factorMat_dual, factorMat_dual] at this
  exact this

variable (hy : y.Valid) (hρ : (tgtInst y τ).base.RepOK (decFp (tgtInst y τ).p) ρ)

include hy hρ in
theorem tgt_inv_form {i : ℕ} (hi : i < 3) {β : FMat} (hβ : β ∈ (tgtInst y τ).forms.getD i [])
    (g : (tgtInst y τ).base.H) :
    (ρ (fj i) g)ᵀ * decMat (decFp (tgtInst y τ).p) ((tgtInst y τ).base.d (fj i))
      ((tgtInst y τ).base.d (fk i)) β * ρ (fk i) g =
    decMat (decFp (tgtInst y τ).p) ((tgtInst y τ).base.d (fj i)) ((tgtInst y τ).base.d (fk i)) β :=
  (tgt_mem_Bsp hy hi hρ _).1 (Submodule.subset_span ⟨β, hβ, rfl⟩) g

/-- The image of an insertion at position 1 (`e_{a₀}^* ⊗ β`). -/
theorem tgt_L_ins₀ {a₀ : ℕ} (ha₀ : a₀ < (tgtInst y τ).d 0) {β : FMat}
    (hB : cmat (ρ := ρ) h 1 * decMat (decFp (tgtInst y τ).p) ((tgtInst y τ).base.d 1)
      ((tgtInst y τ).base.d 2) β * (cmat (ρ := ρ) h 2)ᵀ =
      decMat (decFp (tgtInst y τ).p) ((tgtInst y τ).base.d 1) ((tgtInst y τ).base.d 2) β) :
    (tgtInst y τ).base.L ρ h *ᵥ triCoord ((tgtInst y τ).d 1) ((tgtInst y τ).d 2)
        (tgtInst y τ).base.D (fun a b c => if a = a₀ then entry (tgtInst y τ).p β b c else 0) =
      ∑ a₁ : Fin ((tgtInst y τ).base.d 0), cmat (ρ := ρ) h 0 a₁ ⟨a₀, ha₀⟩ •
        triCoord ((tgtInst y τ).d 1) ((tgtInst y τ).d 2) (tgtInst y τ).base.D
          (fun a b c => if a = (a₁ : ℕ) then entry (tgtInst y τ).p β b c else 0) := by
  funext k
  obtain ⟨⟨a, b, c⟩, rfl⟩ := (tIdxE (tgtInst y τ).base.d).surjective k
  rw [tgt_L_tIdxE]
  have ef : (fun (a : Fin ((tgtInst y τ).base.d 0)) (b : Fin ((tgtInst y τ).base.d 1))
      (c : Fin ((tgtInst y τ).base.d 2)) =>
      triCoord ((tgtInst y τ).d 1) ((tgtInst y τ).d 2) (tgtInst y τ).base.D
        (fun a b c => if a = a₀ then entry (tgtInst y τ).p β b c else 0)
        (tIdxE (tgtInst y τ).base.d (a, b, c))) =
      fun a b c => if a = ⟨a₀, ha₀⟩ then decMat (decFp (tgtInst y τ).p) ((tgtInst y τ).base.d 1)
        ((tgtInst y τ).base.d 2) β b c else 0 := by
    funext a b c
    erw [triCoord_tIdxE]
    simp only [Fin.ext_iff]
    rfl
  rw [ef, tensorAct_ins₀ _ _ _ _ _ hB]
  beta_reduce
  erw [Finset.sum_apply]
  rw [Finset.sum_eq_single a]
  · erw [Pi.smul_apply, smul_eq_mul]
    erw [triCoord_tIdxE]
    simp only [↓reduceIte]
    rfl
  · intro a₁ _ hne
    erw [Pi.smul_apply, smul_eq_mul]
    erw [triCoord_tIdxE]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => hne (Fin.ext h').symm), mul_zero]
  · simp

/-- The image of an insertion at position 2. -/
theorem tgt_L_ins₁ {b₀ : ℕ} (hb₀ : b₀ < (tgtInst y τ).d 1) {β : FMat}
    (hB : cmat (ρ := ρ) h 0 * decMat (decFp (tgtInst y τ).p) ((tgtInst y τ).base.d 0)
      ((tgtInst y τ).base.d 2) β * (cmat (ρ := ρ) h 2)ᵀ =
      decMat (decFp (tgtInst y τ).p) ((tgtInst y τ).base.d 0) ((tgtInst y τ).base.d 2) β) :
    (tgtInst y τ).base.L ρ h *ᵥ triCoord ((tgtInst y τ).d 1) ((tgtInst y τ).d 2)
        (tgtInst y τ).base.D (fun a b c => if b = b₀ then entry (tgtInst y τ).p β a c else 0) =
      ∑ b₁ : Fin ((tgtInst y τ).base.d 1), cmat (ρ := ρ) h 1 b₁ ⟨b₀, hb₀⟩ •
        triCoord ((tgtInst y τ).d 1) ((tgtInst y τ).d 2) (tgtInst y τ).base.D
          (fun a b c => if b = (b₁ : ℕ) then entry (tgtInst y τ).p β a c else 0) := by
  funext k
  obtain ⟨⟨a, b, c⟩, rfl⟩ := (tIdxE (tgtInst y τ).base.d).surjective k
  rw [tgt_L_tIdxE]
  have ef : (fun (a : Fin ((tgtInst y τ).base.d 0)) (b : Fin ((tgtInst y τ).base.d 1))
      (c : Fin ((tgtInst y τ).base.d 2)) =>
      triCoord ((tgtInst y τ).d 1) ((tgtInst y τ).d 2) (tgtInst y τ).base.D
        (fun a b c => if b = b₀ then entry (tgtInst y τ).p β a c else 0)
        (tIdxE (tgtInst y τ).base.d (a, b, c))) =
      fun a b c => if b = ⟨b₀, hb₀⟩ then decMat (decFp (tgtInst y τ).p) ((tgtInst y τ).base.d 0)
        ((tgtInst y τ).base.d 2) β a c else 0 := by
    funext a b c
    erw [triCoord_tIdxE]
    simp only [Fin.ext_iff]
    rfl
  rw [ef, tensorAct_ins₁ _ _ _ _ _ hB]
  beta_reduce
  erw [Finset.sum_apply]
  rw [Finset.sum_eq_single b]
  · erw [Pi.smul_apply, smul_eq_mul]
    erw [triCoord_tIdxE]
    simp only [↓reduceIte]
    rfl
  · intro b₁ _ hne
    erw [Pi.smul_apply, smul_eq_mul]
    erw [triCoord_tIdxE]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => hne (Fin.ext h').symm), mul_zero]
  · simp

/-- The image of an insertion at position 3. -/
theorem tgt_L_ins₂ {c₀ : ℕ} (hc₀ : c₀ < (tgtInst y τ).d 2) {β : FMat}
    (hB : cmat (ρ := ρ) h 0 * decMat (decFp (tgtInst y τ).p) ((tgtInst y τ).base.d 0)
      ((tgtInst y τ).base.d 1) β * (cmat (ρ := ρ) h 1)ᵀ =
      decMat (decFp (tgtInst y τ).p) ((tgtInst y τ).base.d 0) ((tgtInst y τ).base.d 1) β) :
    (tgtInst y τ).base.L ρ h *ᵥ triCoord ((tgtInst y τ).d 1) ((tgtInst y τ).d 2)
        (tgtInst y τ).base.D (fun a b c => if c = c₀ then entry (tgtInst y τ).p β a b else 0) =
      ∑ c₁ : Fin ((tgtInst y τ).base.d 2), cmat (ρ := ρ) h 2 c₁ ⟨c₀, hc₀⟩ •
        triCoord ((tgtInst y τ).d 1) ((tgtInst y τ).d 2) (tgtInst y τ).base.D
          (fun a b c => if c = (c₁ : ℕ) then entry (tgtInst y τ).p β a b else 0) := by
  funext k
  obtain ⟨⟨a, b, c⟩, rfl⟩ := (tIdxE (tgtInst y τ).base.d).surjective k
  rw [tgt_L_tIdxE]
  have ef : (fun (a : Fin ((tgtInst y τ).base.d 0)) (b : Fin ((tgtInst y τ).base.d 1))
      (c : Fin ((tgtInst y τ).base.d 2)) =>
      triCoord ((tgtInst y τ).d 1) ((tgtInst y τ).d 2) (tgtInst y τ).base.D
        (fun a b c => if c = c₀ then entry (tgtInst y τ).p β a b else 0)
        (tIdxE (tgtInst y τ).base.d (a, b, c))) =
      fun a b c => if c = ⟨c₀, hc₀⟩ then decMat (decFp (tgtInst y τ).p) ((tgtInst y τ).base.d 0)
        ((tgtInst y τ).base.d 1) β a b else 0 := by
    funext a b c
    erw [triCoord_tIdxE]
    simp only [Fin.ext_iff]
    rfl
  rw [ef, tensorAct_ins₂ _ _ _ _ _ hB]
  beta_reduce
  erw [Finset.sum_apply]
  rw [Finset.sum_eq_single c]
  · erw [Pi.smul_apply, smul_eq_mul]
    erw [triCoord_tIdxE]
    simp only [↓reduceIte]
    rfl
  · intro c₁ _ hne
    erw [Pi.smul_apply, smul_eq_mul]
    erw [triCoord_tIdxE]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => hne (Fin.ext h').symm), mul_zero]
  · simp

include hy hρ in
/-- **The pairing submodule of a target is invariant** (`tensor:pairing-submodule`). -/
theorem tgt_image_invariant :
    ∀ w ∈ (tgtInst y τ).pairingImage,
      (tgtInst y τ).base.L ρ h *ᵥ w ∈ (tgtInst y τ).pairingImage := by
  have hle : (tgtInst y τ).pairingImage ≤
      (tgtInst y τ).pairingImage.comap (Matrix.toLin' ((tgtInst y τ).base.L ρ h)) := by
    rw [PairingInst.pairingImage, Submodule.span_le]
    rintro w ((⟨a₀, ha₀, β, hβ, rfl⟩ | ⟨a₀, ha₀, β, hβ, rfl⟩) | ⟨a₀, ha₀, β, hβ, rfl⟩)
    · rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.toLin'_apply,
        tgt_L_ins₀ h ha₀ (contra_form (ρ 1) (ρ 2) _ h
          (tgt_inv_form hy hρ (i := 0) (by norm_num) hβ h⁻¹))]
      exact mem_image_sum _ _ fun a₁ => Submodule.subset_span
        (Or.inl (Or.inl ⟨a₁, a₁.2, β, hβ, rfl⟩))
    · rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.toLin'_apply,
        tgt_L_ins₁ h ha₀ (contra_form (ρ 0) (ρ 2) _ h
          (tgt_inv_form hy hρ (i := 1) (by norm_num) hβ h⁻¹))]
      exact mem_image_sum _ _ fun a₁ => Submodule.subset_span
        (Or.inl (Or.inr ⟨a₁, a₁.2, β, hβ, rfl⟩))
    · rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.toLin'_apply,
        tgt_L_ins₂ h ha₀ (contra_form (ρ 0) (ρ 1) _ h
          (tgt_inv_form hy hρ (i := 2) (by norm_num) hβ h⁻¹))]
      exact mem_image_sum _ _ fun a₁ => Submodule.subset_span
        (Or.inr ⟨a₁, a₁.2, β, hβ, rfl⟩)
  intro w hw
  exact hle hw

end Inv

end GroupIso.W4Cubic