import GroupIso.MatrixGroup.Alternating

/-!
# `app:matrix-alternating-realization`: the auxiliary tensors

`app:matrix-alternating-realization`. Elementary facts about `A = F_p^a ⊗ F_p^m` (`Tens`), the action
`perm(π) ⊗ μ` (`permTens`) and the subspace `P_aug ⊗ M` (`InAug`):

* `tp y z = y ⊗ z`, `ed j k = e_j - e_k`; `permTens_tp`: `(perm(π) ⊗ μ)(y ⊗ z) = π y ⊗ μ z`;
* `inAug_decomp`: `P_aug ⊗ M` is spanned by the `(e_k - e_{a-1}) ⊗ f_r`;
* `eq_zero_of_const`: a constant tensor with a zero letter is zero;
* `Pres ε h ψ μ`: `h ε = ε (perm(ψ) ⊗ μ)` on `P_aug ⊗ M`, and its uniqueness
  (`pres_unique`, `app:matrix-alternating-realization`: the pair `(π_h, μ_h)` is determined by `h`);
* `presSub ε`: the group of the `h` with such a pair, and the homomorphisms `psiHom`, `muHom`
  (`π_{hh'} = π_h π_{h'}`, `μ_{hh'} = μ_h μ_{h'}`, `app:matrix-alternating-realization`).
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup Matrix

variable {p : ℕ} [Fact p.Prime] {a m : ℕ}

/-- The pure tensor `y ⊗ z`. -/
def tp (y : Fin a → ZMod p) (z : Fin m → ZMod p) : Tens p a m := fun j r => y j * z r

/-- `e_j - e_k`. -/
def ed (j k : Fin a) : Fin a → ZMod p := Pi.single j 1 - Pi.single k 1

theorem tp_apply (y : Fin a → ZMod p) (z : Fin m → ZMod p) (j : Fin a) (r : Fin m) :
    tp y z j r = y j * z r := rfl

theorem tp_add_right (y : Fin a → ZMod p) (z z' : Fin m → ZMod p) :
    tp y (z + z') = tp y z + tp y z' := by
  funext j r; simp [tp, mul_add]

theorem tp_smul_right (y : Fin a → ZMod p) (c : ZMod p) (z : Fin m → ZMod p) :
    tp y (c • z) = c • tp y z := by
  funext j r; simp [tp]; ring

theorem tp_zero_right (y : Fin a → ZMod p) : tp y (0 : Fin m → ZMod p) = 0 := by
  funext j r; simp [tp]

theorem ed_apply (j k i : Fin a) :
    (ed j k : Fin a → ZMod p) i = (if i = j then 1 else 0) - (if i = k then 1 else 0) := by
  simp [ed, Pi.single_apply]

theorem permTens_tp (π : Equiv.Perm (Fin a)) (μ : Matrix (Fin m) (Fin m) (ZMod p))
    (y : Fin a → ZMod p) (z : Fin m → ZMod p) :
    permTens π μ (tp y z) = tp (fun i => y (π.symm i)) (μ *ᵥ z) := by
  funext j r
  simp only [permTens, tp, mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

theorem ed_comp_symm (π : Equiv.Perm (Fin a)) (j k : Fin a) :
    (fun i => (ed j k : Fin a → ZMod p) (π.symm i)) = ed (π j) (π k) := by
  funext i
  simp only [ed_apply, Equiv.symm_apply_eq]

theorem permTens_tp_ed (π : Equiv.Perm (Fin a)) (μ : Matrix (Fin m) (Fin m) (ZMod p))
    (j k : Fin a) (z : Fin m → ZMod p) :
    permTens π μ (tp (ed j k) z) = tp (ed (π j) (π k)) (μ *ᵥ z) := by
  rw [permTens_tp, ed_comp_symm]

theorem inAug_tp_ed (j k : Fin a) (z : Fin m → ZMod p) : InAug (tp (ed j k) z) := by
  intro r
  simp only [tp, ed_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]

theorem permTens_add (π : Equiv.Perm (Fin a)) (μ : Matrix (Fin m) (Fin m) (ZMod p))
    (Y Z : Tens p a m) : permTens π μ (Y + Z) = permTens π μ Y + permTens π μ Z := by
  funext j; simp [permTens, mulVec_add]

theorem permTens_smul (π : Equiv.Perm (Fin a)) (μ : Matrix (Fin m) (Fin m) (ZMod p))
    (c : ZMod p) (Y : Tens p a m) : permTens π μ (c • Y) = c • permTens π μ Y := by
  funext j; simp [permTens, mulVec_smul]

/-- `perm(π) ⊗ μ` as a linear map. -/
def permTensL (π : Equiv.Perm (Fin a)) (μ : Matrix (Fin m) (Fin m) (ZMod p)) :
    Tens p a m →ₗ[ZMod p] Tens p a m where
  toFun := permTens π μ
  map_add' := permTens_add π μ
  map_smul' := permTens_smul π μ

theorem permTens_mul (π π' : Equiv.Perm (Fin a)) (μ μ' : Matrix (Fin m) (Fin m) (ZMod p))
    (Y : Tens p a m) : permTens π μ (permTens π' μ' Y) = permTens (π * π') (μ * μ') Y := by
  funext j
  simp [permTens, mulVec_mulVec, Equiv.Perm.mul_def]

theorem permTens_one (Y : Tens p a m) : permTens 1 1 Y = Y := by
  funext j; simp only [permTens, one_mulVec]; rfl

theorem inAug_permTens (π : Equiv.Perm (Fin a)) (μ : Matrix (Fin m) (Fin m) (ZMod p))
    {Y : Tens p a m} (hY : InAug Y) : InAug (permTens π μ Y) := by
  intro r
  have h1 : ∑ j, (μ *ᵥ Y (π.symm j)) r = ∑ j, (μ *ᵥ Y j) r :=
    Equiv.sum_comp π.symm (fun j => (μ *ᵥ Y j) r)
  have h2 : ∑ j, Y j = 0 := funext fun r => by rw [Finset.sum_apply]; exact hY r
  have h3 : ∑ j, (μ *ᵥ Y j) r = (μ *ᵥ ∑ j, Y j) r := by
    rw [← Finset.sum_apply, Matrix.mulVec_sum]
  simp only [permTens]
  rw [h1, h3, h2, mulVec_zero]
  rfl

theorem inAug_add {Y Z : Tens p a m} (hY : InAug Y) (hZ : InAug Z) : InAug (Y + Z) := by
  intro r; simp [Finset.sum_add_distrib, hY r, hZ r]

theorem inAug_smul (c : ZMod p) {Y : Tens p a m} (hY : InAug Y) : InAug (c • Y) := by
  intro r; simp [← Finset.mul_sum, hY r]

theorem inAug_zero : InAug (0 : Tens p a m) := by intro r; simp

theorem inAug_sub {Y Z : Tens p a m} (hY : InAug Y) (hZ : InAug Z) : InAug (Y - Z) := by
  intro r; simp [Finset.sum_sub_distrib, hY r, hZ r]

/-! ### Constant tensors -/

theorem isConstT_sub {Y Z : Tens p a m} (hY : IsConstT Y) (hZ : IsConstT Z) : IsConstT (Y - Z) := by
  intro k j j'; simp [hY k j j', hZ k j j']

/-- A constant tensor with a zero letter is zero. -/
theorem eq_zero_of_const {Y : Tens p a m} (hY : IsConstT Y) {l : Fin a} (hl : ∀ r, Y l r = 0) :
    Y = 0 := by
  funext j r
  rw [hY r j l, hl r]; rfl

/-! ### The basis of `P_aug ⊗ M` -/

/-- The last letter. -/
def lastL (a : ℕ) (ha : 0 < a) : Fin a := ⟨a - 1, by omega⟩

/-- **`P_aug ⊗ M` is spanned by the `(e_k - e_{a-1}) ⊗ f_r`**, `k < a - 1`. -/
theorem inAug_decomp (ha : 0 < a) {Y : Tens p a m} (hY : InAug Y) :
    Y = ∑ k : Fin a, ∑ r : Fin m, (if k = lastL a ha then 0 else Y k r) •
      tp (ed k (lastL a ha)) (Pi.single r 1) := by
  funext j s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tp, ed_apply, Pi.single_apply]
  simp only [mul_ite, mul_one, mul_zero]
  by_cases hj : j = lastL a ha
  · subst hj
    have h1 := hY s
    have hsplit : ∑ k : Fin a, Y k s = Y (lastL a ha) s +
        ∑ k : Fin a, (if k = lastL a ha then 0 else Y k s) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (lastL a ha))]
      congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (lastL a ha))]
      simp only [ite_true, add_zero]
      exact Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
    rw [h1] at hsplit
    have : Y (lastL a ha) s = -∑ k : Fin a, (if k = lastL a ha then 0 else Y k s) := by
      rw [eq_neg_iff_add_eq_zero]; exact hsplit.symm
    rw [this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = lastL a ha
    · simp [hk]
    · simp [hk, Ne.symm hk]
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hk
      by_cases hkl : k = lastL a ha
      · simp [hkl]
      · simp [hkl, Ne.symm hk, hj]
    · simp

/-! ### Presentations and their uniqueness -/

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- `h ε = ε (perm(ψ) ⊗ μ)` on `P_aug ⊗ M`. -/
def Pres (ε : Tens p a m →ₗ[ZMod p] V) (h : V →ₗ[ZMod p] V) (ψ : Equiv.Perm (Fin a))
    (μ : Matrix (Fin m) (Fin m) (ZMod p)) : Prop :=
  ∀ Y, InAug Y → h (ε Y) = ε (permTens ψ μ Y)

/-- The kernel of `ε` on `P_aug ⊗ M` is the constant tensors. -/
def KerConst (ε : Tens p a m →ₗ[ZMod p] V) : Prop := ∀ Y, InAug Y → (ε Y = 0 ↔ IsConstT Y)

/-- `ε ((e_j - e_k) ⊗ z) = 0` forces `z = 0` (`a ≥ 3`). -/
theorem eq_zero_of_eps_tp {ε : Tens p a m →ₗ[ZMod p] V} (hε : KerConst ε) (ha : 3 ≤ a)
    {j k : Fin a} (hjk : j ≠ k) {z : Fin m → ZMod p} (h : ε (tp (ed j k) z) = 0) : z = 0 := by
  have hc := (hε _ (inAug_tp_ed j k z)).1 h
  obtain ⟨l, hlj, hlk⟩ : ∃ l : Fin a, l ≠ j ∧ l ≠ k := by
    by_contra hno
    push Not at hno
    have : (Finset.univ : Finset (Fin a)) ⊆ {j, k} := fun l _ => by
      by_cases hl : l = j
      · simp [hl]
      · simp [hno l hl]
    have := Finset.card_le_card this
    simp only [Finset.card_univ, Fintype.card_fin] at this
    have := Finset.card_le_two (a := j) (b := k)
    omega
  have h0 := eq_zero_of_const hc (l := l) fun r => by simp [tp, ed_apply, hlj, hlk]
  funext r
  have := congrFun (congrFun h0 j) r
  simpa [tp, ed_apply, hjk] using this

theorem exists_ne3 {a : ℕ} (ha : 5 ≤ a) (x y z w : Fin a) :
    ∃ l : Fin a, l ≠ x ∧ l ≠ y ∧ l ≠ z ∧ l ≠ w := by
  by_contra hno
  push Not at hno
  have : (Finset.univ : Finset (Fin a)) ⊆ {x, y, z, w} := fun l _ => by
    by_cases h1 : l = x
    · simp [h1]
    by_cases h2 : l = y
    · simp [h2]
    by_cases h3 : l = z
    · simp [h3]
    simp [hno l h1 h2 h3]
  have h := Finset.card_le_card this
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have : ({x, y, z, w} : Finset (Fin a)).card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
    simp
  omega

/-- **Equality of pure root tensors modulo `ε`**: if `ε((e_j - e_k) ⊗ x) = ε((e_{j'} - e_{k'}) ⊗ x')`
with `a ≥ 5`, then the tensors are equal. -/
theorem tp_eq_of_eps {ε : Tens p a m →ₗ[ZMod p] V} (hε : KerConst ε) (ha : 5 ≤ a)
    {j k j' k' : Fin a} {x x' : Fin m → ZMod p}
    (h : ε (tp (ed j k) x) = ε (tp (ed j' k') x')) : tp (ed j k) x = tp (ed j' k') x' := by
  have hc := (hε _ (inAug_sub (inAug_tp_ed j k x) (inAug_tp_ed j' k' x'))).1
    (by rw [map_sub, h, sub_self])
  obtain ⟨l, h1, h2, h3, h4⟩ := exists_ne3 ha j k j' k'
  have h0 := eq_zero_of_const hc (l := l) fun r => by simp [tp, ed_apply, h1, h2, h3, h4]
  exact sub_eq_zero.1 h0

/-- **Uniqueness of `(π_h, μ_h)`** (`app:matrix-alternating-realization`): for `a ≥ 5`, `m ≥ 1` and `μ` injective,
`perm(ψ) ⊗ μ` and `perm(ψ') ⊗ μ'` agree modulo `ε` on `P_aug ⊗ M` only if `ψ = ψ'`, `μ = μ'`. -/
theorem pres_eq {ε : Tens p a m →ₗ[ZMod p] V} (hε : KerConst ε) (ha : 5 ≤ a) (hm : 0 < m)
    {ψ ψ' : Equiv.Perm (Fin a)} {μ μ' : Matrix (Fin m) (Fin m) (ZMod p)}
    (hμ : Function.Injective (μ *ᵥ ·))
    (h : ∀ Y, InAug Y → ε (permTens ψ μ Y) = ε (permTens ψ' μ' Y)) : ψ = ψ' ∧ μ = μ' := by
  have key : ∀ (j k : Fin a) (z : Fin m → ZMod p),
      tp (ed (ψ j) (ψ k)) (μ *ᵥ z) = tp (ed (ψ' j) (ψ' k)) (μ' *ᵥ z) := fun j k z => by
    have := h _ (inAug_tp_ed j k z)
    rw [permTens_tp_ed, permTens_tp_ed] at this
    exact tp_eq_of_eps hε ha this
  -- a vector `z` with `μ z ≠ 0`
  set r0 : Fin m := ⟨0, hm⟩
  have hz : μ *ᵥ Pi.single r0 1 ≠ 0 := by
    intro h0
    have := hμ (h0.trans (mulVec_zero μ).symm)
    have := congrFun this r0
    simp at this
  obtain ⟨s, hs⟩ : ∃ s, (μ *ᵥ Pi.single r0 1) s ≠ 0 := by
    by_contra hno; push Not at hno; exact hz (funext hno)
  -- the letters
  have hmem : ∀ j k : Fin a, j ≠ k → ψ j = ψ' j ∨ ψ j = ψ' k := by
    intro j k hjk
    have := congrFun (congrFun (key j k (Pi.single r0 1)) (ψ j)) s
    by_contra hno
    push Not at hno
    simp [tp, ed_apply, ψ.injective.ne hjk, hno.1, hno.2] at this
    exact hs (by simpa [mulVec_single] using this)
  have hψ : ψ = ψ' := by
    ext j
    obtain ⟨k1, k2, h1, h2, h12⟩ : ∃ k1 k2 : Fin a, k1 ≠ j ∧ k2 ≠ j ∧ k1 ≠ k2 := by
      obtain ⟨l, hl1, hl2, hl3, -⟩ := exists_ne3 ha j j j j
      obtain ⟨l', hl1', hl2', hl3', -⟩ := exists_ne3 ha j l j l
      exact ⟨l, l', hl1, hl1', hl2'.symm⟩
    rcases hmem j k1 (Ne.symm h1) with e1 | e1
    · exact congrArg Fin.val e1
    rcases hmem j k2 (Ne.symm h2) with e2 | e2
    · exact congrArg Fin.val e2
    exact absurd (ψ'.injective (e1.symm.trans e2)) h12
  subst hψ
  refine ⟨rfl, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin a, k ≠ ⟨0, by omega⟩ := ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hμμ : ∀ z, μ *ᵥ z = μ' *ᵥ z := fun z => by
    funext t
    have := congrFun (congrFun (key ⟨0, by omega⟩ k z) (ψ ⟨0, by omega⟩)) t
    simpa [tp, ed_apply, ψ.injective.ne (Ne.symm hk)] using this
  ext i j
  have := congrFun (hμμ (Pi.single j 1)) i
  simpa [mulVec_single] using this

/-! ### The group of presented elements -/

theorem pres_mul {ε : Tens p a m →ₗ[ZMod p] V} {g h : V →ₗ[ZMod p] V} {ψ ψ' : Equiv.Perm (Fin a)}
    {μ μ' : Matrix (Fin m) (Fin m) (ZMod p)} (hg : Pres ε g ψ μ) (hh : Pres ε h ψ' μ') :
    Pres ε (g ∘ₗ h) (ψ * ψ') (μ * μ') := fun Y hY => by
  rw [LinearMap.comp_apply, hh Y hY, hg _ (inAug_permTens _ _ hY), permTens_mul]

theorem pres_one (ε : Tens p a m →ₗ[ZMod p] V) : Pres ε LinearMap.id 1 1 := fun Y _ => by
  rw [permTens_one]; rfl

/-- The group of the `h ∈ GL(V)` presented through `ε` by some `perm(ψ) ⊗ μ`, `μ` invertible. -/
def presSub (ε : Tens p a m →ₗ[ZMod p] V) : Subgroup (GLin (ZMod p) V) where
  carrier := {g | ∃ ψ μ, IsUnit μ ∧ Pres ε (g : V →ₗ[ZMod p] V) ψ μ}
  one_mem' := ⟨1, 1, isUnit_one, pres_one ε⟩
  mul_mem' := fun {g h} ⟨ψ, μ, hμ, hg⟩ ⟨ψ', μ', hμ', hh⟩ =>
    ⟨ψ * ψ', μ * μ', hμ.mul hμ', by
      rw [Units.val_mul, Module.End.mul_eq_comp]; exact pres_mul hg hh⟩
  inv_mem' := fun {g} ⟨ψ, μ, hμ, hg⟩ => by
    refine ⟨ψ⁻¹, ↑(hμ.unit⁻¹), Units.isUnit _, fun Y hY => ?_⟩
    have h1 := hg _ (inAug_permTens ψ⁻¹ (↑(hμ.unit⁻¹)) hY)
    rw [permTens_mul, mul_inv_cancel, IsUnit.mul_val_inv, permTens_one] at h1
    have h2 := congrArg (fun x => ((g⁻¹ : GLin (ZMod p) V) : V →ₗ[ZMod p] V) x) h1
    rw [← h2]
    change (((g⁻¹ * g : GLin (ZMod p) V) : V →ₗ[ZMod p] V)) _ = _
    rw [inv_mul_cancel]; rfl

section Hom

variable {ε : Tens p a m →ₗ[ZMod p] V} (hε : KerConst ε) (ha : 5 ≤ a) (hm : 0 < m)
include hε ha hm

omit [AddCommGroup V] [Module (ZMod p) V] hε ha hm in
theorem isUnit_injective {μ : Matrix (Fin m) (Fin m) (ZMod p)} (hμ : IsUnit μ) :
    Function.Injective (μ *ᵥ ·) := fun x y hxy => by
  have := congrArg (fun z => (↑(hμ.unit⁻¹) : Matrix (Fin m) (Fin m) (ZMod p)) *ᵥ z) hxy
  simpa only [mulVec_mulVec, IsUnit.val_inv_mul, one_mulVec] using this

omit hm in
theorem pres_unique' (hm : 0 < m) {g : V →ₗ[ZMod p] V} {ψ ψ' : Equiv.Perm (Fin a)}
    {μ μ' : Matrix (Fin m) (Fin m) (ZMod p)} (hμ : IsUnit μ) (h : Pres ε g ψ μ)
    (h' : Pres ε g ψ' μ') : ψ = ψ' ∧ μ = μ' :=
  pres_eq hε ha hm (isUnit_injective hμ) fun Y hY => by rw [← h Y hY, h' Y hY]

/-- `π_h`. -/
noncomputable def psiH (g : presSub ε) : Equiv.Perm (Fin a) := g.2.choose

/-- `μ_h`. -/
noncomputable def muH (g : presSub ε) : Matrix (Fin m) (Fin m) (ZMod p) := g.2.choose_spec.choose

omit hε ha hm in
theorem muH_isUnit (g : presSub ε) : IsUnit (muH g) := g.2.choose_spec.choose_spec.1

omit hε ha hm in
theorem pres_psiH (g : presSub ε) :
    Pres ε ((g : GLin (ZMod p) V) : V →ₗ[ZMod p] V) (psiH g) (muH g) :=
  g.2.choose_spec.choose_spec.2

theorem psiH_eq {g : presSub ε} {ψ : Equiv.Perm (Fin a)} {μ : Matrix (Fin m) (Fin m) (ZMod p)}
    (h : Pres ε ((g : GLin (ZMod p) V) : V →ₗ[ZMod p] V) ψ μ) : psiH g = ψ ∧ muH g = μ :=
  pres_unique' hε ha hm (muH_isUnit g) (pres_psiH g) h

/-- `h ↦ π_h` as a homomorphism. -/
noncomputable def psiHom : presSub ε →* Equiv.Perm (Fin a) where
  toFun := psiH
  map_one' := (psiH_eq hε ha hm (g := 1) (pres_one ε)).1
  map_mul' g h := (psiH_eq hε ha hm (g := g * h) (by
    rw [Subgroup.coe_mul, Units.val_mul, Module.End.mul_eq_comp]
    exact pres_mul (pres_psiH g) (pres_psiH h))).1

/-- `h ↦ μ_h` as a homomorphism. -/
noncomputable def muHom : presSub ε →* Matrix (Fin m) (Fin m) (ZMod p) where
  toFun := muH
  map_one' := (psiH_eq hε ha hm (g := 1) (pres_one ε)).2
  map_mul' g h := (psiH_eq hε ha hm (g := g * h) (by
    rw [Subgroup.coe_mul, Units.val_mul, Module.End.mul_eq_comp]
    exact pres_mul (pres_psiH g) (pres_psiH h))).2

theorem psiHom_apply (g : presSub ε) : psiHom hε ha hm g = psiH g := rfl
theorem muHom_apply (g : presSub ε) : muHom hε ha hm g = muH g := rfl

end Hom

/-- An element presented with a matrix `μ` is presented with an invertible one: if `g` is
invertible and `ε` has kernel the constant tensors on `P_aug ⊗ M` (`a ≥ 3`), `μ` is injective. -/
theorem isUnit_of_pres {ε : Tens p a m →ₗ[ZMod p] V} (hε : KerConst ε) (ha : 3 ≤ a)
    {g : GLin (ZMod p) V} {ψ : Equiv.Perm (Fin a)} {μ : Matrix (Fin m) (Fin m) (ZMod p)}
    (h : Pres ε (g : V →ₗ[ZMod p] V) ψ μ) : IsUnit μ := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have j0 : Fin a := ⟨0, by omega⟩
  have j1 : Fin a := ⟨1, by omega⟩
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin μ)).2 fun z hz => ?_
  have hz' : μ *ᵥ z = 0 := hz
  have h1 := h _ (inAug_tp_ed (⟨0, by omega⟩ : Fin a) ⟨1, by omega⟩ z)
  rw [permTens_tp_ed, hz', tp_zero_right, map_zero] at h1
  have h2 : ε (tp (ed (⟨0, by omega⟩ : Fin a) ⟨1, by omega⟩) z) = 0 := by
    have := congrArg (fun x => ((g⁻¹ : GLin (ZMod p) V) : V →ₗ[ZMod p] V) x) h1
    simp only [map_zero] at this
    rw [← this]
    change _ = (((g⁻¹ * g : GLin (ZMod p) V) : V →ₗ[ZMod p] V)) _
    rw [inv_mul_cancel]; rfl
  exact eq_zero_of_eps_tp hε ha (by simp [Fin.ext_iff]) h2

end GroupIso.W4AltDom
