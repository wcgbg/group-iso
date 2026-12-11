import GroupIso.Deg2.W5Cl.FixedAlg
import GroupIso.Deg2.W5Cl.WMat

/-!
# The coordinates of `W⁺` on lists

The list algorithm (`W5Cl/FixedAlg.lean`) numbers the coordinates of `W⁺` by `V_i` at
`offV i + a`, `V_i^*` at `offV i + d_i + a` and the added coordinate at `2 Σ_i d_i`
(`eW`); `eWEquiv` is the resulting bijection `WIdx R ≃ Fin (wN R.dims)`, and `gamL_decode` says
that the list `gamL` of a generator decodes to its action `gamM` in these coordinates.
-/

namespace GroupIso.W5Cl

open Matrix GroupIso.Classical Deg2.Alg2.FpA

noncomputable section

/-! ### Offsets -/

theorem sumN_eq (l : List ℕ) : sumN l = l.sum := MTC.Alg.sumL_eq l

theorem sumN_take_succ {dims : List ℕ} {i : ℕ} (h : i < dims.length) :
    sumN (dims.take (i + 1)) = sumN (dims.take i) + dN dims i := by
  rw [sumN_eq, sumN_eq, List.sum_take_succ _ _ h, dN, List.getD_eq_getElem _ _ h]

theorem offV_succ {dims : List ℕ} {i : ℕ} (h : i < dims.length) :
    offV dims (i + 1) = offV dims i + 2 * dN dims i := by
  rw [offV, offV, sumN_take_succ h]; ring

theorem offV_of_le {dims : List ℕ} {i : ℕ} (h : dims.length ≤ i) :
    offV dims i = 2 * sumN dims := by
  rw [offV, List.take_of_length_le h]

theorem offV_le_succ (dims : List ℕ) (i : ℕ) : offV dims i ≤ offV dims (i + 1) := by
  by_cases h : i < dims.length
  · rw [offV_succ h]; omega
  · rw [offV_of_le (by omega), offV_of_le (by omega)]

theorem offV_mono {dims : List ℕ} {i i' : ℕ} (h : i ≤ i') : offV dims i ≤ offV dims i' :=
  monotone_nat_of_le_succ (offV_le_succ dims) h

theorem offV_le_total (dims : List ℕ) (i : ℕ) : offV dims i ≤ 2 * sumN dims := by
  by_cases h : i ≤ dims.length
  · calc offV dims i ≤ offV dims dims.length := offV_mono h
      _ = 2 * sumN dims := offV_of_le le_rfl
  · rw [offV_of_le (by omega)]

/-- Within the blocks of `i < t`, a coordinate lies in the block of a unique index. -/
theorem block_unique {dims : List ℕ} {i i' a : ℕ} (hi : i < dims.length) (hi' : i' < dims.length)
    (ha : a < 2 * dN dims i) (h1 : offV dims i' ≤ offV dims i + a)
    (h2 : offV dims i + a < offV dims i' + 2 * dN dims i') : i' = i := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := offV_mono (dims := dims) (Nat.succ_le_of_lt h)
    rw [offV_succ hi'] at this
    omega
  · have := offV_mono (dims := dims) (Nat.succ_le_of_lt h)
    rw [offV_succ hi] at this
    omega

theorem block_lt {dims : List ℕ} {i a : ℕ} (hi : i < dims.length) (ha : a < 2 * dN dims i) :
    offV dims i + a < 2 * sumN dims := by
  have := offV_le_total dims (i + 1)
  rw [offV_succ hi] at this
  omega

/-! ### The coordinates of `W⁺` -/

variable (R : ReprRedInst)

/-- The list coordinate of a coordinate of `W⁺`. -/
def eW : WIdx R → ℕ
  | Sum.inl ⟨i, Sum.inl a⟩ => offV R.dims i + a
  | Sum.inl ⟨i, Sum.inr a⟩ => offV R.dims i + dN R.dims i + a
  | Sum.inr _ => 2 * sumN R.dims

theorem eW_lt (x : WIdx R) : eW R x < wN R.dims := by
  rcases x with ⟨i, a | a⟩ | a
  · have ha : (a : ℕ) < dN R.dims i := a.2
    have := block_lt (dims := R.dims) (a := a) i.2 (by omega)
    simp only [eW, wN]; omega
  · have ha : (a : ℕ) < dN R.dims i := a.2
    have := block_lt (dims := R.dims) (a := dN R.dims i + a) i.2 (by omega)
    simp only [eW, wN]; omega
  · simp [eW, wN]

theorem eW_injective : Function.Injective (eW R) := by
  intro x y h
  rcases x with ⟨i, a | a⟩ | a <;> rcases y with ⟨i', b | b⟩ | b <;> simp only [eW] at h
  all_goals try (rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b])
  · have ha : (a : ℕ) < dN R.dims i := a.2
    have hb : (b : ℕ) < dN R.dims i' := b.2
    have hii : i' = i := Fin.ext (block_unique (dims := R.dims) i.2 i'.2 (a := a) (by omega)
      (by omega) (by omega))
    subst hii
    have : a = b := Fin.ext (by omega)
    subst this; rfl
  · exfalso
    have ha : (a : ℕ) < dN R.dims i := a.2
    have hb : (b : ℕ) < dN R.dims i' := b.2
    have hii : i' = i := Fin.ext (block_unique (dims := R.dims) i.2 i'.2 (a := a) (by omega)
      (by omega) (by omega))
    subst hii
    omega
  · exfalso
    have ha : (a : ℕ) < dN R.dims i := a.2
    have := block_lt (dims := R.dims) (a := a) i.2 (by omega)
    omega
  · exfalso
    have ha : (a : ℕ) < dN R.dims i := a.2
    have hb : (b : ℕ) < dN R.dims i' := b.2
    have hii : i' = i := Fin.ext (block_unique (dims := R.dims) i.2 i'.2 (a := dN R.dims i + a)
      (by omega) (by omega) (by omega))
    subst hii
    omega
  · have ha : (a : ℕ) < dN R.dims i := a.2
    have hb : (b : ℕ) < dN R.dims i' := b.2
    have hii : i' = i := Fin.ext (block_unique (dims := R.dims) i.2 i'.2 (a := dN R.dims i + a)
      (by omega) (by omega) (by omega))
    subst hii
    have : a = b := Fin.ext (by omega)
    subst this; rfl
  · exfalso
    have ha : (a : ℕ) < dN R.dims i := a.2
    have := block_lt (dims := R.dims) (a := dN R.dims i + a) i.2 (by omega)
    omega
  · exfalso
    have hb : (b : ℕ) < dN R.dims i' := b.2
    have := block_lt (dims := R.dims) (a := b) i'.2 (by omega)
    omega
  · exfalso
    have hb : (b : ℕ) < dN R.dims i' := b.2
    have := block_lt (dims := R.dims) (a := dN R.dims i' + b) i'.2 (by omega)
    omega

theorem card_WIdx : Fintype.card (WIdx R) = wN R.dims := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, wN, sumN_eq]
  have : ∑ i : Fin R.t, R.d i = R.dims.sum := by
    rw [← Fin.sum_univ_getElem]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [← this, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The coordinates of `W⁺` on lists.** -/
def eWEquiv : WIdx R ≃ Fin (wN R.dims) :=
  Equiv.ofBijective (fun x => ⟨eW R x, eW_lt R x⟩) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨fun x y h => eW_injective R (congrArg Fin.val h), by rw [card_WIdx, Fintype.card_fin]⟩)

@[simp] theorem eWEquiv_apply (x : WIdx R) : (eWEquiv R x : ℕ) = eW R x := rfl

/-! ### Blocks on lists -/

theorem inV_iff (x : WIdx R) {i : ℕ} (hi : i < R.t) :
    (offV R.dims i ≤ eW R x ∧ eW R x < offV R.dims i + dN R.dims i) ↔
      ∃ a, x = Sum.inl ⟨⟨i, hi⟩, Sum.inl a⟩ := by
  constructor
  · intro ⟨h1, h2⟩
    rcases x with ⟨i', a | a⟩ | a <;> simp only [eW] at h1 h2
    · have ha : (a : ℕ) < dN R.dims i' := a.2
      have := block_unique (dims := R.dims) i'.2 hi (a := a) (by omega) h1 (by omega)
      subst this
      exact ⟨a, rfl⟩
    · exfalso
      have ha : (a : ℕ) < dN R.dims i' := a.2
      have := block_unique (dims := R.dims) i'.2 hi (a := dN R.dims i' + a) (by omega) (by omega)
        (by omega)
      subst this
      omega
    · exfalso
      have := offV_le_total R.dims (i + 1)
      rw [offV_succ hi] at this
      omega
  · rintro ⟨a, rfl⟩
    have ha : (a : ℕ) < dN R.dims i := a.2
    simp only [eW]; omega

theorem inD_iff (x : WIdx R) {i : ℕ} (hi : i < R.t) :
    (offV R.dims i + dN R.dims i ≤ eW R x ∧ eW R x < offV R.dims i + 2 * dN R.dims i) ↔
      ∃ a, x = Sum.inl ⟨⟨i, hi⟩, Sum.inr a⟩ := by
  constructor
  · intro ⟨h1, h2⟩
    rcases x with ⟨i', a | a⟩ | a <;> simp only [eW] at h1 h2
    · exfalso
      have ha : (a : ℕ) < dN R.dims i' := a.2
      have := block_unique (dims := R.dims) i'.2 hi (a := a) (by omega) (by omega) (by omega)
      subst this
      omega
    · have ha : (a : ℕ) < dN R.dims i' := a.2
      have := block_unique (dims := R.dims) i'.2 hi (a := dN R.dims i' + a) (by omega) (by omega)
        (by omega)
      subst this
      exact ⟨a, rfl⟩
    · exfalso
      have := offV_le_total R.dims (i + 1)
      rw [offV_succ hi] at this
      omega
  · rintro ⟨a, rfl⟩
    have ha : (a : ℕ) < dN R.dims i := a.2
    simp only [eW]; omega

theorem eW_inr_ne (x : WIdx R) (hx : ∀ a, x ≠ Sum.inr a) : eW R x < 2 * sumN R.dims := by
  rcases x with ⟨i, a | a⟩ | a
  · have ha : (a : ℕ) < dN R.dims i := a.2
    have := block_lt (dims := R.dims) (a := a) i.2 (by omega)
    simpa [eW] using this
  · have ha : (a : ℕ) < dN R.dims i := a.2
    have := block_lt (dims := R.dims) (a := dN R.dims i + a) i.2 (by omega)
    simp only [eW]; omega
  · exact absurd rfl (hx a)

/-- The entry of `blkEnt` at two coordinates of `W⁺`. -/
theorem blkEnt_eW (p : ℕ) (gk invs : List FMat) (x y : WIdx R) {i : ℕ} (hi : i < R.t) :
    blkEnt p R.dims gk invs (eW R x) (eW R y) i =
      match x, y with
      | Sum.inl ⟨i₁, Sum.inl a⟩, Sum.inl ⟨i₂, Sum.inl b⟩ =>
        if (i₁ : ℕ) = i ∧ (i₂ : ℕ) = i then md p (elt (gk.getD i []) a b) else 0
      | Sum.inl ⟨i₁, Sum.inr a⟩, Sum.inl ⟨i₂, Sum.inr b⟩ =>
        if (i₁ : ℕ) = i ∧ (i₂ : ℕ) = i then md p (elt (invs.getD i []) b a) else 0
      | _, _ => 0 := by
  have hV := fun z => inV_iff R z hi
  have hD := fun z => inD_iff R z hi
  have c1 : (offV R.dims i ≤ eW R x ∧ eW R x < offV R.dims i + dN R.dims i ∧
      offV R.dims i ≤ eW R y ∧ eW R y < offV R.dims i + dN R.dims i) ↔
      (∃ a, x = Sum.inl ⟨⟨i, hi⟩, Sum.inl a⟩) ∧ ∃ b, y = Sum.inl ⟨⟨i, hi⟩, Sum.inl b⟩ := by
    rw [← hV x, ← hV y]; tauto
  have c2 : (offV R.dims i + dN R.dims i ≤ eW R x ∧ eW R x < offV R.dims i + 2 * dN R.dims i ∧
      offV R.dims i + dN R.dims i ≤ eW R y ∧ eW R y < offV R.dims i + 2 * dN R.dims i) ↔
      (∃ a, x = Sum.inl ⟨⟨i, hi⟩, Sum.inr a⟩) ∧ ∃ b, y = Sum.inl ⟨⟨i, hi⟩, Sum.inr b⟩ := by
    rw [← hD x, ← hD y]; tauto
  unfold blkEnt
  by_cases h1 : (∃ a, x = Sum.inl ⟨⟨i, hi⟩, Sum.inl a⟩) ∧ ∃ b, y = Sum.inl ⟨⟨i, hi⟩, Sum.inl b⟩
  · rw [ite_eq_left (c1.2 h1)]
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h1
    simp [eW]
  rw [ite_eq_right (fun h => h1 (c1.1 h))]
  by_cases h2 : (∃ a, x = Sum.inl ⟨⟨i, hi⟩, Sum.inr a⟩) ∧ ∃ b, y = Sum.inl ⟨⟨i, hi⟩, Sum.inr b⟩
  · rw [ite_eq_left (c2.2 h2)]
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h2
    simp only [eW]
    rw [show offV R.dims i + dN R.dims i + (b : ℕ) - offV R.dims i - dN R.dims i = b by omega,
      show offV R.dims i + dN R.dims i + (a : ℕ) - offV R.dims i - dN R.dims i = a by omega]
    simp
  rw [ite_eq_right (fun h => h2 (c2.1 h))]
  rcases x with ⟨i₁, a | a⟩ | a <;> rcases y with ⟨i₂, b | b⟩ | b <;> simp only
  · rw [ite_eq_right]
    rintro ⟨e1, e2⟩
    rcases i₁ with ⟨i₁, h₁⟩
    rcases i₂ with ⟨i₂, h₂⟩
    simp only at e1 e2
    subst e1 e2
    exact h1 ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  · rw [ite_eq_right]
    rintro ⟨e1, e2⟩
    rcases i₁ with ⟨i₁, h₁⟩
    rcases i₂ with ⟨i₂, h₂⟩
    simp only at e1 e2
    subst e1 e2
    exact h2 ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩

theorem gamFold_cast {p : ℕ} [Fact p.Prime] (dims : List ℕ) (gk invs : List FMat) (r c n : ℕ) :
    (((List.range n).foldl (gamStep p dims gk invs r c) 0 : ℕ) : ZMod p) =
      ∑ i ∈ Finset.range n, ((blkEnt p dims gk invs r c i : ℕ) : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, gamStep, cast_md,
      Nat.cast_add, ih, Finset.sum_range_succ]

theorem decFp_elt {p : ℕ} (A : FMat) (a b : ℕ) :
    decFp p ((A.getD a []).getD b []) = (elt A a b : ZMod p) := rfl

/-- **The action of a generator on `W⁺`, on lists** (`family:projected-equation-construction`). -/
theorem gamEnt_decode [Fact R.p.Prime] {g : R.Amb} {gk : List FMat}
    (hgk : ∀ i : Fin R.t, ((g i : GL _ _) : Matrix _ _ (ZMod R.p)) =
      decMat (decFp R.p) (R.d i) (R.d i) (gk.getD i [])) (x y : WIdx R) :
    ((gamEnt R.p R.dims gk (invsL R.p R.dims gk) (eW R x) (eW R y) : ℕ) : ZMod R.p) =
      gamM R g x y := by
  have hinv : ∀ i : Fin R.t, decMat (decFp R.p) (R.d i) (R.d i) ((invsL R.p R.dims gk).getD i []) =
      (((g i)⁻¹ : GL _ _) : Matrix _ _ (ZMod R.p)) := by
    intro i
    rw [invsL, getD_map_range _ _ i.2]
    show decMat (decFp R.p) (R.d i) (R.d i) (matInvP R.p (R.d i) (gk.getD i [])) = _
    rw [decMat_matInvP (R.d i) (gk.getD i [])
      (B := (((g i)⁻¹ : GL _ _) : Matrix _ _ (ZMod R.p))) (by rw [← hgk, ← Units.val_mul,
        mul_inv_cancel, Units.val_one]), ← hgk, Matrix.coe_units_inv]
  unfold gamEnt
  by_cases hxy : x = Sum.inr 0 ∧ y = Sum.inr 0
  · obtain ⟨rfl, rfl⟩ := hxy
    simp [eW, gamM]
  have hnot : ¬ (eW R x = 2 * sumN R.dims ∧ eW R y = 2 * sumN R.dims) := by
    rintro ⟨h1, h2⟩
    apply hxy
    constructor
    · rcases x with ⟨i, a⟩ | a
      · exact absurd h1 (by have := eW_inr_ne R (Sum.inl ⟨i, a⟩) (by simp); omega)
      · rw [Fin.fin_one_eq_zero a]
    · rcases y with ⟨i, a⟩ | a
      · exact absurd h2 (by have := eW_inr_ne R (Sum.inl ⟨i, a⟩) (by simp); omega)
      · rw [Fin.fin_one_eq_zero a]
  rw [ite_eq_right hnot, gamFold_cast, Finset.sum_congr rfl fun i hi => by
    rw [blkEnt_eW R _ _ _ x y (Finset.mem_range.1 hi)]]
  rcases x with ⟨i₁, a | a⟩ | a <;> rcases y with ⟨i₂, b | b⟩ | b <;> simp only [Nat.cast_zero,
    Finset.sum_const_zero]
  · by_cases h : i₁ = i₂
    · subst h
      rw [Finset.sum_eq_single (i₁ : ℕ)]
      · rw [ite_eq_left ⟨rfl, rfl⟩, cast_md]
        have := gamM_posL R g (some (i₁, false)) a b
        simp only [posL] at this
        rw [this]
        simp only [blkL, hgk]
        rfl
      · intro i _ hi
        rw [ite_eq_right (fun h => hi h.1.symm), Nat.cast_zero]
      · intro h; exact absurd (Finset.mem_range.2 i₁.2) h
    · rw [gamM_apply_ne R (by simp [lab, h])]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (fun h' => h (Fin.ext (h'.1.trans h'.2.symm))), Nat.cast_zero]
  · exact (gamM_apply_ne R (by simp [lab])).symm
  · exact (gamM_apply_ne R (by simp [lab])).symm
  · exact (gamM_apply_ne R (by simp [lab])).symm
  · by_cases h : i₁ = i₂
    · subst h
      rw [Finset.sum_eq_single (i₁ : ℕ)]
      · rw [ite_eq_left ⟨rfl, rfl⟩, cast_md]
        have := gamM_posL R g (some (i₁, true)) a b
        simp only [posL] at this
        rw [this]
        simp only [blkL, dualHomR, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk, transpose_apply]
        rw [← decFp_elt, ← hinv i₁]
        rfl
      · intro i _ hi
        rw [ite_eq_right (fun h => hi h.1.symm), Nat.cast_zero]
      · intro h; exact absurd (Finset.mem_range.2 i₁.2) h
    · rw [gamM_apply_ne R (by simp [lab, h])]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (fun h' => h (Fin.ext (h'.1.trans h'.2.symm))), Nat.cast_zero]
  · exact (gamM_apply_ne R (by simp [lab])).symm
  · exact (gamM_apply_ne R (by simp [lab])).symm
  · exact (gamM_apply_ne R (by simp [lab])).symm
  · exact absurd ⟨by rw [Fin.fin_one_eq_zero a], by rw [Fin.fin_one_eq_zero b]⟩ hxy

end

end GroupIso.W5Cl
