import GroupIso.Deg2.W6Cl.ShiftReal

/-!
# The scalar-shift tuples in odd characteristic: shift vectors in the target model

The flattened coordinates of a target model (`ModelPres.unflat`, `family:odd-target-models`) read on the
shift vectors of the algorithm of `W6Cl/ShiftAlg.lean`:

* `unflat_embJ`: the shift vector `embJ j l` is the scalar matrix `l I` in the first copy of the
  summand `j` and `0` elsewhere;
* `unflat_cOf`: the shift vector of a path is the sum of those of its steps;
* `unflat_injective`: the flattened coordinates determine the vector.
-/

namespace GroupIso.W6Cl

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA

noncomputable section

/-! ### Offsets -/

section Offsets

variable (M : ModelPres)

theorem off_succ (j : ℕ) (hj : j < M.s) : M.off (j + 1) = M.off j + (M.S ⟨j, hj⟩).size := by
  simp only [ModelPres.off]
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hj]
  simp

theorem off_mono {j j' : ℕ} (h : j ≤ j') : M.off j ≤ M.off j' := by
  simp only [ModelPres.off]
  exact List.Sublist.sum_le_sum ((List.take_sublist_take_left h).map _) fun _ _ => Nat.zero_le _

theorem off_disjoint {j j' : ℕ} (hj : j < M.s) (h : j < j') :
    M.off j + (M.S ⟨j, hj⟩).size ≤ M.off j' := by
  rw [← off_succ M j hj]
  exact off_mono M h

theorem off_s : M.off M.s = M.dim := by
  simp [ModelPres.off, ModelPres.dim]

theorem mdimS_eq : mdimS M.summands = M.dim := by
  rw [mdimS, offM_eq, off_s]

theorem offM_getD {j : ℕ} : offM M.summands j = M.off j := offM_eq M j

end Offsets

/-! ### Additivity -/

section Add

theorem vget_add' {P N : ℕ} (u v : Fin N → ZMod P) (k : ℕ) :
    vget (u + v) k = vget u k + vget v k := by
  unfold vget
  split_ifs <;> simp

theorem unflat_add' (M : ModelPres) {P N : ℕ} [NeZero P] (hP : ∀ j, (M.S j).field.p = P)
    (u v : Fin N → ZMod P) : M.unflat (u + v) = M.unflat u + M.unflat v := by
  funext j
  refine Prod.ext ?_ ?_ <;>
  · ext x y
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Matrix.add_apply]
    simp only [ModelPres.unflat, SumPres.unflat]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [vget_add', cast_val_add (hP j), map_add, add_mul]

theorem unflat_zero' (M : ModelPres) {P N : ℕ} [NeZero P] (hP : ∀ j, (M.S j).field.p = P) :
    M.unflat (0 : Fin N → ZMod P) = 0 := by
  have := unflat_add' M hP (0 : Fin N → ZMod P) 0
  rw [add_zero] at this
  exact left_eq_add.mp this

end Add

/-! ### Shift vectors -/

section Embed

theorem idx_first_lt {a b f x y t : ℕ} (hx : x < a) (hy : y < b) (ht : t < f) :
    (x * b + y) * f + t < a * b * f := by
  calc (x * b + y) * f + t < (x * b + y) * f + f := by omega
    _ = (x * b + y + 1) * f := by ring
    _ ≤ (x * b + b) * f := Nat.mul_le_mul_right _ (by omega)
    _ = (x + 1) * b * f := by ring
    _ ≤ a * b * f := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem idx_second_lt {a b f x y t : ℕ} (hx : x < a) (hy : y < b) (ht : t < f) :
    ((a + x) * b + y) * f + t < 2 * (a * b * f) := by
  have := idx_first_lt (a := a + a) (b := b) (f := f) (x := a + x) (y := y) (t := t) (by omega) hy ht
  calc ((a + x) * b + y) * f + t < (a + a) * b * f := this
    _ = 2 * (a * b * f) := by ring

theorem idx_second_ge {a b f x y t : ℕ} :
    a * b * f ≤ ((a + x) * b + y) * f + t := by
  calc a * b * f ≤ ((a + x) * b + y) * f := Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ _ := Nat.le_add_right _ _

theorem div_first {b f x y t : ℕ} (hy : y < b) (ht : t < f) :
    ((x * b + y) * f + t) / f / b = x ∧ ((x * b + y) * f + t) / f % b = y ∧
      ((x * b + y) * f + t) % f = t := by
  have hf : 0 < f := by omega
  have h1 : ((x * b + y) * f + t) / f = x * b + y := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hf, Nat.div_eq_of_lt ht, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, zero_add]
  · rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

variable {P : ℕ} [hP : Fact P.Prime]

theorem vget_decVec {N : ℕ} (v : FVec) {k : ℕ} (hk : k < N) :
    vget (decVec (decFp P) N v) k = (vel v k : ZMod P) := by
  simp only [vget, hk, dite_true, decVec]
  rfl

omit hP in
theorem vel_embedVec {mdim off a b f k : ℕ} (l : FElt) (hk : k < mdim) :
    vel (embedVec P mdim off a b f l) k =
      if off ≤ k ∧ k < off + a * b * f ∧ (k - off) / f / b = (k - off) / f % b then
        md P (l.getD ((k - off) % f) 0) else 0 := by
  simp only [vel, embedVec]
  rw [getD_map_range _ _ hk]
  rfl

theorem cast_val_natCast {q : ℕ} (h : q = P) (n : ℕ) :
    (((n : ZMod P).val : ℕ) : ZMod q) = (n : ZMod q) := by
  subst h
  exact ZMod.natCast_zmod_val _

variable (J : QTMTInst) (o : ReprRedOut)

theorem embJ_eq (j : Fin o.model.s) (l : FElt) :
    embJ J o.model.summands j l = embedVec J.field.p o.model.dim (o.model.off j) (o.model.S j).a
      (o.model.S j).b (o.model.S j).field.deg l := by
  have hgd : o.model.summands.getD j defS = o.model.S j := List.getD_eq_getElem _ _ j.2
  unfold embJ
  rw [hgd, offM_getD, mdimS_eq]
  rfl

/-- **The shift vector of a summand, on its summand**: the scalar matrix `l I` in the first copy. -/
theorem unflat_embJ_self [Fact J.field.p.Prime] (hP : ∀ j, (o.model.S j).field.p = J.field.p)
    (_hV : ∀ j, (o.model.S j).field.Valid) (j : Fin o.model.s) (l : FElt)
    (hl : l.length = (o.model.S j).field.deg) :
    o.model.unflat (decVec (decFp J.field.p) o.model.dim (embJ J o.model.summands j l)) j =
      (scalarRect ((o.model.S j).field.dec l), 0) := by
  rw [embJ_eq]
  have hle := off_add_size_le o.model j
  have hsz : (o.model.S j).size = 2 * ((o.model.S j).a * (o.model.S j).b * (o.model.S j).field.deg) :=
    rfl
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [ModelPres.unflat, SumPres.unflat, scalarRect]
    have hk : ∀ t : Fin (o.model.S j).field.deg, o.model.off j + ((x : ℕ) * (o.model.S j).b + y) *
        (o.model.S j).field.deg + t < o.model.dim := fun t => by
      have := idx_first_lt x.2 y.2 t.2; omega
    simp_rw [vget_decVec _ (hk _), vel_embedVec _ (hk _), Nat.add_assoc, Nat.add_sub_cancel_left]
    have hc : ∀ t : Fin (o.model.S j).field.deg,
        ((x : ℕ) * (o.model.S j).b + y) * (o.model.S j).field.deg + t < (o.model.S j).a *
          (o.model.S j).b * (o.model.S j).field.deg := fun t => idx_first_lt x.2 y.2 t.2
    split_ifs with hxy
    · rw [dec_eq_coef l hl]
      refine Finset.sum_congr rfl fun t _ => ?_
      obtain ⟨h1, h2, h3⟩ := div_first (x := (x : ℕ)) y.2 t.2
      rw [ite_eq_left ⟨Nat.le_add_right _ _, by have := hc t; omega, by rw [h1, h2]; exact hxy⟩, h3,
        cast_md, cast_val_natCast (hP j)]
    · refine Finset.sum_eq_zero fun t _ => ?_
      obtain ⟨h1, h2, h3⟩ := div_first (x := (x : ℕ)) y.2 t.2
      rw [ite_eq_right (fun h => hxy (by have := h.2.2; rw [h1, h2] at this; exact this))]
      simp
  · ext x y
    simp only [ModelPres.unflat, SumPres.unflat, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hk : o.model.off j + (((o.model.S j).a + x) * (o.model.S j).b + y) *
        (o.model.S j).field.deg + t < o.model.dim := by
      have := idx_second_lt x.2 y.2 t.2; omega
    rw [vget_decVec _ hk, vel_embedVec _ hk, ite_eq_right (fun h => by
      have := h.2.1
      have := idx_second_ge (a := (o.model.S j).a) (b := (o.model.S j).b)
        (f := (o.model.S j).field.deg) (x := x) (y := y) (t := t)
      omega)]
    simp

/-- **The shift vector of a summand vanishes on the other summands.** -/
theorem unflat_embJ_ne [Fact J.field.p.Prime] (j j' : Fin o.model.s) (hjj : j' ≠ j) (l : FElt) :
    o.model.unflat (decVec (decFp J.field.p) o.model.dim (embJ J o.model.summands j l)) j' = 0 := by
  rw [embJ_eq]
  have hle := off_add_size_le o.model j'
  have hsz : ∀ j : Fin o.model.s, (o.model.S j).size =
      2 * ((o.model.S j).a * (o.model.S j).b * (o.model.S j).field.deg) := fun _ => rfl
  -- the ranges of the two summands are disjoint
  have hdisj : ∀ k, o.model.off j' ≤ k → k < o.model.off j' + (o.model.S j').size →
      ¬(o.model.off j ≤ k ∧ k < o.model.off j + (o.model.S j).a * (o.model.S j).b *
        (o.model.S j).field.deg) := by
    intro k hk1 hk2 ⟨hk3, hk4⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjj) with h | h
    · have := off_disjoint o.model j'.2 h
      simp only [Fin.eta] at this
      omega
    · have := off_disjoint o.model j.2 h
      simp only [Fin.eta] at this
      have := hsz j
      omega
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [ModelPres.unflat, SumPres.unflat, Prod.fst_zero, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h1 := idx_first_lt x.2 y.2 t.2
    have hk : o.model.off j' + ((x : ℕ) * (o.model.S j').b + y) * (o.model.S j').field.deg + t <
        o.model.dim := by have := hsz j'; omega
    rw [vget_decVec _ hk, vel_embedVec _ hk, ite_eq_right (fun h => hdisj _ (by omega)
      (by have := hsz j'; omega) ⟨h.1, h.2.1⟩)]
    simp
  · ext x y
    simp only [ModelPres.unflat, SumPres.unflat, Prod.snd_zero, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h1 := idx_second_lt x.2 y.2 t.2
    have hk : o.model.off j' + (((o.model.S j').a + x) * (o.model.S j').b + y) *
        (o.model.S j').field.deg + t < o.model.dim := by have := hsz j'; omega
    rw [vget_decVec _ hk, vel_embedVec _ hk, ite_eq_right (fun h => hdisj _ (by omega)
      (by have := hsz j'; omega) ⟨h.1, h.2.1⟩)]
    simp

theorem unflat_cOf [Fact J.field.p.Prime] (hP : ∀ j, (o.model.S j).field.p = J.field.p)
    (π : List (ℕ × FElt)) :
    o.model.unflat (decVec (decFp J.field.p) o.model.dim (cOf J o.model.summands π)) =
      (π.map fun q => o.model.unflat (decVec (decFp J.field.p) o.model.dim
        (embJ J o.model.summands q.1 q.2))).sum := by
  induction π using List.reverseRecOn with
  | nil =>
    have h0 : decVec (decFp J.field.p) o.model.dim (zeroV (mdimS o.model.summands)) = 0 := by
      funext k
      simp only [decVec, zeroV]
      rw [getD_map_range _ _ (show (k : ℕ) < mdimS o.model.summands by rw [mdimS_eq]; exact k.2)]
      simp [decFp]
    simp [cOf, h0, unflat_zero' o.model hP]
  | append_singleton π q ih =>
    rw [show q = (q.1, q.2) from rfl, cOf_append, ← mdimS_eq o.model, decVec_vecAddP,
      mdimS_eq o.model, unflat_add' o.model hP, ih]
    simp

/-- A power-basis combination vanishes only with all its coefficients. -/
theorem coef_eq_zero_of_sum {F : FieldPres} (hV : F.Valid) (c : Fin F.deg → ZMod F.p)
    (h : ∑ t : Fin F.deg, ((c t : ZMod F.p) : F.K) * AdjoinRoot.root F.toPoly ^ (t : ℕ) = 0)
    (t : Fin F.deg) : c t = 0 := by
  have hli := (FqLA.powBasis hV).linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  refine hli c ?_ t
  rw [← h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [FqLA.powBasis_apply, Algebra.smul_def]
  rfl

end Embed

/-! ### The flattened coordinates determine the vector -/

section Inj

variable {P : ℕ} [hP : Fact P.Prime] (M : ModelPres)

theorem decomp3 (m b f : ℕ) : m = (m / f / b * b + m / f % b) * f + m % f := by
  rw [Nat.div_add_mod' (m / f) b]
  exact (Nat.div_add_mod' m f).symm

theorem off_ge (j : ℕ) (hj : M.s ≤ j) : M.off j = M.dim := by
  simp [ModelPres.off, ModelPres.dim, List.take_of_length_le hj]

/-- Every coordinate lies in one summand. -/
theorem exists_summand {k : ℕ} (hk : k < M.dim) :
    ∃ j : Fin M.s, M.off j ≤ k ∧ k < M.off j + (M.S j).size := by
  have hex : ∃ j, k < M.off (j + 1) := ⟨M.s, by rw [off_ge M _ (by omega)]; exact hk⟩
  set j₀ := Nat.find hex with hj₀
  have h1 : k < M.off (j₀ + 1) := Nat.find_spec hex
  have h2 : M.off j₀ ≤ k := by
    rcases Nat.eq_zero_or_pos j₀ with h | h
    · rw [h]; simp [ModelPres.off]
    · have := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
      rw [show j₀ - 1 + 1 = j₀ by omega] at this
      omega
  have h3 : j₀ < M.s := by
    by_contra h
    rw [off_ge M j₀ (by omega)] at h2
    omega
  refine ⟨⟨j₀, h3⟩, h2, ?_⟩
  rw [← off_succ M j₀ h3]
  exact h1

/-- **The flattened coordinates determine the vector** (on vectors over `F_p`, the summand fields
having characteristic `p`). -/
theorem unflat_injective (hV : ∀ j, (M.S j).field.Valid) (hp : ∀ j, (M.S j).field.p = P)
    {N : ℕ} (hN : N = M.dim) {u v : Fin N → ZMod P} (h : M.unflat u = M.unflat v) : u = v := by
  subst hN
  have hw : ∀ j, M.unflat (u - v) j = 0 := by
    intro j
    have := unflat_add' M hp (u - v) v
    rw [sub_add_cancel, h] at this
    have h2 : M.unflat (u - v) = 0 := add_eq_right.mp this.symm
    rw [h2]; rfl
  funext ⟨k, hk⟩
  rw [← sub_eq_zero]
  show (u - v) ⟨k, hk⟩ = 0
  set w := u - v
  obtain ⟨j, hj1, hj2⟩ := exists_summand M hk
  set S := M.S j
  have hsz : S.size = 2 * (S.a * S.b * S.field.deg) := rfl
  set m := k - M.off j with hm
  have hf : 0 < S.field.deg := (hV j).deg_pos
  -- the decomposition of the position inside the summand
  have key : ∀ (e : ℕ) (t : Fin S.field.deg), k = M.off j + e + t →
      (∑ t' : Fin S.field.deg, ((((vget w (M.off j + e + t')).val :
        ℕ) : ZMod S.field.p) : S.L) * AdjoinRoot.root S.field.toPoly ^ (t' : ℕ)) = 0 →
      w ⟨k, hk⟩ = 0 := by
    intro e t hkt hsum
    have := coef_eq_zero_of_sum (hV j) _ hsum t
    rw [← hkt] at this
    simp only [vget, hk, dite_true] at this
    rw [← ZMod.natCast_zmod_val (w ⟨k, hk⟩)]
    have h2 := (ZMod.natCast_eq_zero_iff _ _).1 this
    rw [hp j] at h2
    exact (ZMod.natCast_eq_zero_iff _ _).2 h2
  by_cases hfirst : m < S.a * S.b * S.field.deg
  · have hb : 0 < S.b := by
      rcases Nat.eq_zero_or_pos S.b with h0 | h0
      · rw [h0] at hfirst; simp at hfirst
      · exact h0
    set x : Fin S.a := ⟨m / S.field.deg / S.b, by
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_lt_of_lt_mul (by
        calc m < S.a * S.b * S.field.deg := hfirst
          _ = S.field.deg * S.b * S.a := by ring)⟩
    set y : Fin S.b := ⟨m / S.field.deg % S.b, Nat.mod_lt _ hb⟩
    set t : Fin S.field.deg := ⟨m % S.field.deg, Nat.mod_lt _ hf⟩
    have hkt : k = M.off j + ((x : ℕ) * S.b + y) * S.field.deg + t := by
      have := decomp3 m S.b S.field.deg
      simp only [x, y, t]
      omega
    exact key _ t hkt (congrArg (fun A : S.Amb => A.1 x y) (hw j))
  · have hb : 0 < S.b := by
      rcases Nat.eq_zero_or_pos S.b with h0 | h0
      · have : S.size = 0 := by rw [hsz, h0]; simp
        omega
      · exact h0
    set m' := m - S.a * S.b * S.field.deg
    have hm' : m' < S.a * S.b * S.field.deg := by omega
    set x : Fin S.a := ⟨m' / S.field.deg / S.b, by
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_lt_of_lt_mul (by
        calc m' < S.a * S.b * S.field.deg := hm'
          _ = S.field.deg * S.b * S.a := by ring)⟩
    set y : Fin S.b := ⟨m' / S.field.deg % S.b, Nat.mod_lt _ hb⟩
    set t : Fin S.field.deg := ⟨m' % S.field.deg, Nat.mod_lt _ hf⟩
    have hkt : k = M.off j + ((S.a + (x : ℕ)) * S.b + y) * S.field.deg + t := by
      have h1 := decomp3 m' S.b S.field.deg
      have h2 : ((S.a + m' / S.field.deg / S.b) * S.b + m' / S.field.deg % S.b) * S.field.deg +
          m' % S.field.deg = S.a * S.b * S.field.deg +
          ((m' / S.field.deg / S.b * S.b + m' / S.field.deg % S.b) * S.field.deg + m' % S.field.deg) := by
        ring
      simp only [x, y, t]
      omega
    exact key _ t hkt (congrArg (fun A : S.Amb => A.2 x y) (hw j))

end Inj

end

end GroupIso.W6Cl
