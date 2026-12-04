import GroupIso.Deg2.R2.Convert

/-!
# The structural part of `transport:joint-core`: the joint matrix image of a call

`rewrite:step-evaluate` (step R2(a), the joint image `ρ_U : H → GL(⊕_a U_a)`) and `transport:joint-core` (the
proof of `transport:joint-core`, which reads the active factors inside the joint module). The
joint matrix image `H_J = (jointInst f).H` of a call `f` (`GroupIso.Deg2.R2.jointInst`) acts on
`⊕_a U_a ⊕ F_p^{d - v}` by block-diagonal matrices. This file proves the facts about this
presentation used by `GroupIso.Deg2.R2b.selected_structure`:

* `JPL.off_succ`, `JPL.owner_eq`, `JPL.exists_block`: the offsets of the factor modules in the
  joint module, and the factor module owning a coordinate.
* `JPL.mulVec_row`, `JPL.mat_embed`: a joint matrix acts on the block of an active factor by the
  matrix of the generator on that factor.
* `JPL.isUnit_mat`: a joint matrix with invertible blocks is invertible.
* `emb f a n`: the coordinate embedding of the factor module `a` of `f` into the joint module.
* `range_emb`: its range is the block `jBlock f a`.
* `emb_invariant`, `emb_irreducible`: on calls satisfying the invariants, the block of an active
  factor is invariant under `H_J`, and irreducible when the active factors are
  (`IrredActive`).
* `joint_to_call`, `call_to_joint`: for a call `f'` keeping active factors of `f` (`Kept`), every
  element of `H_J` acts on the kept blocks as some element of the group of `f'`, and conversely.

Everything here is proved.
-/

namespace GroupIso.Deg2.R2bStruct

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Matrix

/-! ### Offsets and owners -/

namespace JPL

variable (x : JP)

theorem off_zero : JP.off x 0 = 0 := by simp [JP.off]

theorem off_succ (i : ℕ) : JP.off x (i + 1) = JP.off x i + JP.adim x i := by
  simp [JP.off, List.range_succ, List.flatMap_append]

theorem off_mono {i j : ℕ} (h : i ≤ j) : JP.off x i ≤ JP.off x j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [off_succ]; omega

theorem exists_block {k : ℕ} :
    ∀ N, k < JP.off x N → ∃ a < N, JP.off x a ≤ k ∧ k < JP.off x (a + 1)
  | 0, h => by simp [off_zero] at h
  | N + 1, h => by
    by_cases hk : k < JP.off x N
    · obtain ⟨a, ha, h1, h2⟩ := exists_block N hk
      exact ⟨a, by omega, h1, h2⟩
    · exact ⟨N, by omega, by omega, h⟩

theorem owner_len {k a : ℕ} (h1 : JP.off x a ≤ k) (h2 : k < JP.off x (a + 1)) :
    ∀ n, ((List.range n).filter fun i => JP.off x (i + 1) ≤ k).length = min n a
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, owner_len h1 h2 n]
    by_cases hn : n < a
    · have : JP.off x (n + 1) ≤ k := le_trans (off_mono x (by omega)) h1
      simp [this]; omega
    · have : ¬ JP.off x (n + 1) ≤ k := by
        have := off_mono x (show a + 1 ≤ n + 1 by omega); omega
      simp [this]; omega

theorem owner_eq {k a : ℕ} (ha : a < x.2.2.1.length) (h1 : JP.off x a ≤ k)
    (h2 : k < JP.off x (a + 1)) : JP.owner x k = a := by
  unfold JP.owner; rw [owner_len x h1 h2]; omega

/-- A coordinate below `v` lies in the block of its owner. -/
theorem owner_block {k : ℕ} (hk : k < JP.vv x) :
    JP.owner x k < x.2.2.1.length ∧ JP.off x (JP.owner x k) ≤ k ∧
      k < JP.off x (JP.owner x k + 1) := by
  obtain ⟨a, ha, h1, h2⟩ := exists_block x _ hk
  rw [owner_eq x ha h1 h2]
  exact ⟨ha, h1, h2⟩

theorem off_succ_le_vv {a : ℕ} (ha : a < x.2.2.1.length) : JP.off x (a + 1) ≤ JP.vv x :=
  off_mono x ha

/-! ### Entries of a joint matrix -/

variable {p d : ℕ}

theorem decMat_mat (hd : x.2.1 = d) (j : ℕ) (k l : Fin d) :
    decMat (decFp p) d d (JP.mat x j) k l = (JP.entry x j k l : ZMod p) := by
  subst hd
  simp [JP.mat, decMat, decFp, List.getD_eq_getElem?_getD, k.2, l.2]

/-- The matrix of the generator `j` on the factor module `a`. -/
def gmat (j a : ℕ) : FMat := (x.2.2.2.2.getD j []).getD a []

theorem entry_in (hp : x.1 = p) (hp0 : 0 < p) {a : ℕ} (ha : a < x.2.2.1.length) (j : ℕ)
    {k l : ℕ} (hk1 : JP.off x a ≤ k) (hk2 : k < JP.off x (a + 1)) (hl1 : JP.off x a ≤ l)
    (hl2 : l < JP.off x (a + 1)) :
    (JP.entry x j k l : ZMod p) =
      decFp p ((((gmat x j a).getD (k - JP.off x a) []).getD (l - JP.off x a) [])) := by
  have hv := off_succ_le_vv x ha
  have hok := owner_eq x ha hk1 hk2
  have hol := owner_eq x ha hl1 hl2
  have h1 : k < JP.vv x := by omega
  have h2 : l < JP.vv x := by omega
  simp [JP.entry, JP.blk, Alg2.FpA.md, Alg2.FpA.elt, h1, h2, hol, hok, hp, hp0, decFp, gmat]

theorem entry_out {a : ℕ} (ha : a < x.2.2.1.length) (j : ℕ) {k l : ℕ}
    (hk : ¬ (JP.off x a ≤ k ∧ k < JP.off x (a + 1))) (hl1 : JP.off x a ≤ l)
    (hl2 : l < JP.off x (a + 1)) (hp : 0 < x.1) : (JP.entry x j k l : ZMod x.1) = 0 := by
  have hv := off_succ_le_vv x ha
  have hol := owner_eq x ha hl1 hl2
  unfold JP.entry
  by_cases hkv : k < JP.vv x
  · rw [ite_eq_left hkv]
    have hok := owner_block x hkv
    have hne : JP.owner x k ≠ a := by
      intro h; rw [h] at hok; exact hk ⟨hok.2.1, hok.2.2⟩
    simp only [show l < JP.vv x by omega, hol, decide_true, Bool.true_and]
    rw [ite_eq_right (by simpa using fun h => hne h.symm)]
    simp
  · rw [ite_eq_right hkv]
    unfold Alg2.FpA.md
    rw [ite_eq_left hp, ite_eq_right (by simp; omega)]
    simp

theorem entry_pad (j : ℕ) {k l : ℕ} (hk : JP.vv x ≤ k) (hp : 0 < x.1) :
    (JP.entry x j k l : ZMod x.1) = if k = l then 1 else 0 := by
  unfold JP.entry
  rw [ite_eq_right (by omega)]
  unfold Alg2.FpA.md
  rw [ite_eq_left hp]
  by_cases h : k = l
  · simp [h, ZMod.natCast_mod]
  · simp [h]

/-! ### The action on a block -/

/-- A function `Fin d → R` read on `ℕ`, zero outside `[0, d)`. -/
def zf {R : Type*} [Zero R] (z : Fin d → R) (l : ℕ) : R := if h : l < d then z ⟨l, h⟩ else 0

theorem zf_fin {R : Type*} [Zero R] (z : Fin d → R) (l : Fin d) : zf z l = z l := by
  simp [zf, l.2]

/-- **A row of a joint matrix in the block of the factor module `a`.** -/
theorem mulVec_row [Fact p.Prime] (hp : x.1 = p) (hd : x.2.1 = d) (hvd : JP.vv x ≤ d) {a : ℕ}
    (ha : a < x.2.2.1.length) (j : ℕ) (z : Fin d → ZMod p) (i : Fin (JP.adim x a)) :
    (decMat (decFp p) d d (JP.mat x j) *ᵥ z)
        ⟨JP.off x a + i, by have := off_succ_le_vv x ha; rw [off_succ] at this; omega⟩ =
      ∑ i' : Fin (JP.adim x a), decMat (decFp p) (JP.adim x a) (JP.adim x a) (gmat x j a) i i' *
        zf z (JP.off x a + i') := by
  have hs := off_succ x a
  have hv := off_succ_le_vv x ha
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hon : JP.off x a + JP.adim x a ≤ d := by omega
  rw [Matrix.mulVec, dotProduct]
  have e1 : ∀ l : Fin d, decMat (decFp p) d d (JP.mat x j)
      ⟨JP.off x a + i, by omega⟩ l * z l =
      (fun l : ℕ => (JP.entry x j (JP.off x a + i) l : ZMod p) * zf z l) l := by
    intro l
    simp only [decMat_mat x hd, zf_fin]
  rw [Finset.sum_congr rfl fun l _ => e1 l, Fin.sum_univ_eq_sum_range
    (fun l : ℕ => (JP.entry x j (JP.off x a + i) l : ZMod p) * zf z l) d]
  rw [← Finset.sum_subset (s₁ := Finset.Ico (JP.off x a) (JP.off x a + JP.adim x a))
    (fun l hl => by
      simp only [Finset.mem_Ico] at hl; simp only [Finset.mem_range]; omega)
    (fun l _ hl => by
      simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hl
      have h0 : (JP.entry x j (JP.off x a + i) l : ZMod p) = 0 := by
        have hok := owner_eq x ha (k := JP.off x a + i) (by omega) (by omega)
        by_cases hlv : l < JP.vv x
        · have hol := owner_block x hlv
          have hne : JP.owner x l ≠ a := by
            intro h; rw [h] at hol; omega
          simp [JP.entry, show JP.off x a + (i : ℕ) < JP.vv x by omega, hlv, hok, hne]
        · simp [JP.entry, show JP.off x a + (i : ℕ) < JP.vv x by omega, hlv]
      rw [h0, zero_mul])]
  rw [Finset.sum_Ico_eq_sum_range, show JP.off x a + JP.adim x a - JP.off x a = JP.adim x a by omega,
    ← Fin.sum_univ_eq_sum_range (fun l => (JP.entry x j (JP.off x a + i) (JP.off x a + l) : ZMod p) *
      zf z (JP.off x a + l)) (JP.adim x a)]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [entry_in x hp hp0 ha j (by omega) (by omega) (by omega) (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rfl

end JPL

/-! ### Coordinate embeddings -/

section Embed

variable {p : ℕ}

/-- The embedding of `F_p^n` into `F_p^d` as the coordinates `[o, o + n)`. -/
def embed (d o n : ℕ) : (Fin n → ZMod p) →ₗ[ZMod p] (Fin d → ZMod p) where
  toFun v k := if h : o ≤ k ∧ (k : ℕ) < o + n then v ⟨k - o, by omega⟩ else 0
  map_add' v w := by
    funext k; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by
    funext k; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp

theorem embed_apply (d o n : ℕ) (v : Fin n → ZMod p) (k : Fin d) :
    embed d o n v k = if h : o ≤ k ∧ (k : ℕ) < o + n then v ⟨k - o, by omega⟩ else 0 := rfl

theorem embed_injective {d o n : ℕ} (h : o + n ≤ d) :
    Function.Injective (embed (p := p) d o n) := by
  intro v w hvw
  funext i
  have := congrFun hvw ⟨o + i, by omega⟩
  simp only [embed_apply] at this
  rw [dite_eq_left (by simp), dite_eq_left (by simp)] at this
  simpa using this

theorem mem_range_embed {d o n : ℕ} (h : o + n ≤ d) (z : Fin d → ZMod p) :
    z ∈ LinearMap.range (embed (p := p) d o n) ↔
      ∀ k : Fin d, ¬ (o ≤ k ∧ (k : ℕ) < o + n) → z k = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ k hk
    rw [embed_apply, dite_eq_right hk]
  · intro hz
    refine ⟨fun i => z ⟨o + i, by omega⟩, funext fun k => ?_⟩
    rw [embed_apply]
    split_ifs with hk
    · congr 1; ext; simp; omega
    · exact (hz k hk).symm

end Embed

namespace JPL

variable (x : JP) {p d : ℕ}

/-- **A joint matrix acts on the block of the factor module `a`** by the matrix of the generator
on that factor. -/
theorem mat_embed [Fact p.Prime] (hp : x.1 = p) (hd : x.2.1 = d) (hvd : JP.vv x ≤ d) {a : ℕ}
    (ha : a < x.2.2.1.length) (j : ℕ) (v : Fin (JP.adim x a) → ZMod p) :
    decMat (decFp p) d d (JP.mat x j) *ᵥ embed d (JP.off x a) (JP.adim x a) v =
      embed d (JP.off x a) (JP.adim x a)
        (decMat (decFp p) (JP.adim x a) (JP.adim x a) (gmat x j a) *ᵥ v) := by
  have hs := off_succ x a
  have hv := off_succ_le_vv x ha
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  funext k
  by_cases hk : JP.off x a ≤ k ∧ (k : ℕ) < JP.off x a + JP.adim x a
  · have hrow := mulVec_row x hp hd hvd ha j (embed d (JP.off x a) (JP.adim x a) v)
      ⟨k - JP.off x a, by omega⟩
    have hk' : (⟨JP.off x a + (k - JP.off x a), by omega⟩ : Fin d) = k := by ext; simp; omega
    simp only [hk'] at hrow
    rw [hrow, embed_apply, dite_eq_left hk, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i' _ => ?_
    congr 1
    rw [zf, dite_eq_left (by omega), embed_apply, dite_eq_left (by simp)]
    congr 1; ext; simp
  · rw [embed_apply, dite_eq_right hk, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [embed_apply]
    split_ifs with hl
    · rw [decMat_mat x hd]
      have h0 := entry_out x ha j (k := k) (l := l) (by rw [off_succ]; exact hk)
        hl.1 (by rw [off_succ]; exact hl.2) (by rw [hp]; exact hp0)
      rw [hp] at h0
      rw [h0, zero_mul]
    · rw [mul_zero]

/-- **A joint matrix with invertible blocks is invertible.** -/
theorem isUnit_mat [Fact p.Prime] (hp : x.1 = p) (hd : x.2.1 = d) (hvd : JP.vv x ≤ d) (j : ℕ)
    (hblk : ∀ a < x.2.2.1.length, 0 < JP.adim x a →
      IsUnit (decMat (decFp p) (JP.adim x a) (JP.adim x a) (gmat x j a))) :
    IsUnit (decMat (decFp p) d d (JP.mat x j)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hker : ∀ z, decMat (decFp p) d d (JP.mat x j) *ᵥ z = 0 → z = 0 := by
    intro z hz
    funext k
    by_cases hkv : (k : ℕ) < JP.vv x
    · obtain ⟨hal, h1, h2⟩ := owner_block x hkv
      set a := JP.owner x k
      have hs := off_succ x a
      have hpos : 0 < JP.adim x a := by omega
      set y : Fin (JP.adim x a) → ZMod p := fun i' => zf z (JP.off x a + i')
      have hy : decMat (decFp p) (JP.adim x a) (JP.adim x a) (gmat x j a) *ᵥ y = 0 := by
        funext i
        have := mulVec_row x hp hd hvd hal j z i
        rw [hz] at this
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← this]
        rfl
      have hy0 : y = 0 := by
        have := (Matrix.mulVec_injective_iff_isUnit.2 (hblk a hal hpos))
        exact this (by rw [hy, Matrix.mulVec_zero])
      have := congrFun hy0 ⟨k - JP.off x a, by omega⟩
      simp only [y, Pi.zero_apply, zf] at this
      rw [dite_eq_left (by omega)] at this
      have hk' : (⟨JP.off x a + (k - JP.off x a), by omega⟩ : Fin d) = k := by ext; simp; omega
      rw [hk'] at this
      exact this
    · have := congrFun hz k
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [Finset.sum_eq_single k] at this
      · rw [decMat_mat x hd] at this
        have he := entry_pad x j (k := k) (l := k) (by omega) (by rw [hp]; exact hp0)
        rw [hp] at he
        rw [he, ite_eq_left rfl, one_mul] at this
        exact this
      · intro l _ hl
        rw [decMat_mat x hd]
        have he := entry_pad x j (k := k) (l := l) (by omega) (by rw [hp]; exact hp0)
        rw [hp] at he
        rw [he, ite_eq_right (fun h => hl (Fin.ext h).symm), zero_mul]
      · simp
  intro z w hzw
  have := hker (z - w) (by rw [Matrix.mulVec_sub, hzw, sub_self])
  exact sub_eq_zero.1 this

theorem mat_embed' [Fact p.Prime] (hp : x.1 = p) (hd : x.2.1 = d) (hvd : JP.vv x ≤ d) {a : ℕ}
    (ha : a < x.2.2.1.length) (j : ℕ) {n : ℕ} (hn : JP.adim x a = n) (v : Fin n → ZMod p) :
    decMat (decFp p) d d (JP.mat x j) *ᵥ embed d (JP.off x a) n v =
      embed d (JP.off x a) n (decMat (decFp p) n n (gmat x j a) *ᵥ v) := by
  subst hn
  exact mat_embed x hp hd hvd ha j v

end JPL

/-! ### Invariant subspaces -/

section Invariant

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A linear automorphism mapping `W` into `W` maps it onto `W`. -/
theorem map_equiv_eq (e : V ≃ₗ[K] V) {W : Submodule K V} (h : W.map (e : V →ₗ[K] V) ≤ W) :
    W.map (e : V →ₗ[K] V) = W :=
  Submodule.eq_of_le_of_finrank_eq h (LinearEquiv.finrank_map_eq e W)

/-- The inverse of a linear automorphism preserving `W` preserves `W`. -/
theorem symm_mem_of_map_le (e : V ≃ₗ[K] V) {W : Submodule K V}
    (h : ∀ w ∈ W, e w ∈ W) : ∀ w ∈ W, e.symm w ∈ W := by
  have heq := map_equiv_eq e (W := W) (by rintro _ ⟨w, hw, rfl⟩; exact h w hw)
  intro w hw
  rw [← heq] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  simpa using hw'

/-- **Invariance under a generated subgroup** of `GL(V)` follows from invariance under the
generators. -/
theorem closure_invariant {X : Set (GLin K V)} {W : Submodule K V}
    (hX : ∀ g ∈ X, ∀ w ∈ W, (g : V →ₗ[K] V) w ∈ W) :
    ∀ g ∈ Subgroup.closure X, ∀ w ∈ W, (g : V →ₗ[K] V) w ∈ W := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact hX g hg
  | one => intro w hw; simpa using hw
  | mul g h _ _ ihg ihh => intro w hw; exact ihg _ (ihh w hw)
  | inv g _ ih =>
    intro w hw
    exact symm_mem_of_map_le (LinearMap.GeneralLinearGroup.toLinearEquiv g) ih w hw

/-- Invariance under a matrix gives invariance under its inverse. -/
theorem mulVec_mem_of_inv {n : ℕ} {A B : Matrix (Fin n) (Fin n) K} (hAB : A * B = 1)
    (hBA : B * A = 1) {W : Submodule K (Fin n → K)} (h : ∀ w ∈ W, A *ᵥ w ∈ W) :
    ∀ w ∈ W, B *ᵥ w ∈ W := by
  have h1 : Matrix.toLin' A ∘ₗ Matrix.toLin' B = LinearMap.id := by
    rw [← Matrix.toLin'_mul, hAB, Matrix.toLin'_one]
  have h2 : Matrix.toLin' B ∘ₗ Matrix.toLin' A = LinearMap.id := by
    rw [← Matrix.toLin'_mul, hBA, Matrix.toLin'_one]
  have heq := map_equiv_eq (LinearEquiv.ofLinearMap (Matrix.toLin' A) (Matrix.toLin' B) h1 h2)
    (W := W) (by
      rintro _ ⟨w, hw, rfl⟩
      simpa [Matrix.toLin'_apply] using h w hw)
  intro w hw
  rw [← heq] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  simp only [LinearEquiv.coe_coe, LinearEquiv.coe_ofLinearMap, Matrix.toLin'_apply,
    Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  exact hw'

end Invariant

/-! ### The joint matrix image of a call -/

section Call

variable {f : CallSt}

theorem jp_adim (a : ℕ) : JP.adim (jpOf f) a = if kindOf f a = 0 then f.1.d a else 0 := by
  unfold JP.adim jpOf kindOf QTMTInst.d
  by_cases h : f.2.1.getD a 0 = 0 <;> simp

theorem off_eq_sum (x : JP) (n : ℕ) : JP.off x n = ∑ i ∈ Finset.range n, JP.adim x i := by
  induction n with
  | zero => simp [JPL.off_zero]
  | succ n ih => rw [JPL.off_succ, ih, Finset.sum_range_succ]

theorem vv_eq (f : CallSt) : JP.vv (jpOf f) = vOf f := by
  unfold JP.vv vOf
  rw [off_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jp_adim]

/-- The coordinate embedding of the factor module `a` of `f`, of dimension `n`, into the joint
module `⊕_a U_a ⊕ F_p^{d - v}`. -/
noncomputable def emb (f : CallSt) (a n : ℕ) :
    (Fin n → ZMod f.1.field.p) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f) :=
  embed (origDim f) (JP.off (jpOf f) a) n

theorem off_add_le (hvd : vOf f ≤ origDim f) {a : ℕ} (ha : a < nmod f) (hka : kindOf f a = 0) :
    JP.off (jpOf f) a + f.1.d a ≤ origDim f := by
  have h1 := JPL.off_succ (jpOf f) a
  have h2 := JPL.off_succ_le_vv (jpOf f) ha
  rw [jp_adim, ite_eq_left hka] at h1
  rw [vv_eq] at h2
  omega

theorem emb_injective (hvd : vOf f ≤ origDim f) {a : ℕ} (ha : a < nmod f) (hka : kindOf f a = 0)
    {n : ℕ} (hn : f.1.d a = n) : Function.Injective (emb f a n) := by
  subst hn
  exact embed_injective (off_add_le hvd ha hka)

theorem take_jDims_sum : ∀ a ≤ nmod f, ((jDims f).take a).sum = JP.off (jpOf f) a
  | 0, _ => by simp [JPL.off_zero]
  | a + 1, ha => by
    rw [List.take_add_one, List.sum_append, take_jDims_sum a (by omega), JPL.off_succ]
    have : (jDims f)[a]? = some (JP.adim (jpOf f) a) := by
      simp [jDims, show a < nmod f by omega]
    rw [this]
    simp

/-- The range of the embedding of an active factor is its block `jBlock f a`. -/
theorem range_emb (hvd : vOf f ≤ origDim f) {a : ℕ} (ha : a < nmod f) (hka : kindOf f a = 0) :
    LinearMap.range (emb f a (f.1.d a)) = jBlock f a := by
  ext z
  rw [emb, mem_range_embed (off_add_le hvd ha hka)]
  have hadim : JP.adim (jpOf f) a = f.1.d a := by rw [jp_adim, ite_eq_left hka]
  have hb : ∀ k : ℕ, inBlock (jDims f) a k ↔
      JP.off (jpOf f) a ≤ k ∧ k < JP.off (jpOf f) a + f.1.d a := by
    intro k
    unfold inBlock
    rw [take_jDims_sum a ha.le, take_jDims_sum (a + 1) ha, JPL.off_succ, hadim]
  simp only [jBlock, blockSub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply, hb]

/-- **A joint matrix acts on the block of an active factor** by the generator matrix. -/
theorem emb_gen [Fact f.1.field.p.Prime] (hvd : vOf f ≤ origDim f) {a : ℕ} (ha : a < nmod f)
    (hka : kindOf f a = 0) (j : ℕ) {n : ℕ} (hn : f.1.d a = n) (v : Fin n → ZMod f.1.field.p) :
    matLin f.1.field.p (origDim f) (JP.mat (jpOf f) j) (emb f a n v) =
      emb f a n (decMat (decFp f.1.field.p) n n ((f.1.reps.getD j []).getD a []) *ᵥ v) := by
  have hadim : JP.adim (jpOf f) a = n := by rw [jp_adim, ite_eq_left hka, hn]
  unfold matLin emb
  rw [Matrix.toLin'_apply]
  exact JPL.mat_embed' (p := f.1.field.p) (jpOf f) rfl rfl (by rw [vv_eq]; exact hvd) ha j hadim v

theorem getD_reps_map {p n : ℕ} (reps : List (List FMat)) (i : ℕ) {j : ℕ}
    (hj : j < reps.length) :
    (reps.map fun r => decMat (decFp p) n n (r.getD i [])).getD j 1 =
      decMat (decFp p) n n ((reps.getD j []).getD i []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

/-- The value of a representation on a listed generator. -/
theorem rep_gen {I : QTMTInst} {p : ℕ}
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (hρ : I.RepOK (decFp p) ρ) (hlen : I.reps.length = I.gens.length) {i : ℕ}
    (hi : i < I.dims.length) {j : ℕ} (hj : j < I.gens.length) {σ : Equiv.Perm (Fin I.m)}
    (hσ : PermRep I.m I.gens[j] σ) (hσH : σ ∈ I.H) :
    ρ i ⟨σ, hσH⟩ = decMat (decFp p) (I.d i) (I.d i) ((I.reps.getD j []).getD i []) := by
  have := hρ i hi j hj σ hσ
  rw [getD_reps_map _ _ (by omega)] at this
  exact this

/-- The joint matrix image, with its type written through the call. -/
abbrev HJ (f : CallSt) : Subgroup (GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :=
  (jointInst f).H

variable [Fact f.1.field.p.Prime]

/-- **The generators of the joint image are invertible** on calls with a representation, so
they all pass the rank test of `JP.gens`. -/
theorem gen_mem (hvd : vOf f ≤ origDim f)
    {ρf : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
    (hρf : f.1.RepOK (decFp f.1.field.p) ρf) (hperm : PermsOK f.1.m f.1.gens)
    (hlen : f.1.reps.length = f.1.gens.length) {j : ℕ} (hj : j < f.1.gens.length) :
    ∃ g ∈ HJ f,
      (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) =
        matLin f.1.field.p (origDim f) (JP.mat (jpOf f) j) := by
  obtain ⟨σ, hσ⟩ := hperm _ (List.getElem_mem hj)
  have hunit : IsUnit (decMat (decFp f.1.field.p) (origDim f) (origDim f) (JP.mat (jpOf f) j)) := by
    refine JPL.isUnit_mat (p := f.1.field.p) (jpOf f) rfl rfl (by rw [vv_eq]; exact hvd) j fun a ha hpos => ?_
    have hka : kindOf f a = 0 := by
      by_contra h; rw [jp_adim, ite_eq_right h] at hpos; omega
    have hadim : JP.adim (jpOf f) a = f.1.d a := by rw [jp_adim, ite_eq_left hka]
    rw [hadim, show JPL.gmat (jpOf f) j a = (f.1.reps.getD j []).getD a [] from rfl]
    have := rep_gen hρf hlen ha hj hσ (mem_genGroup_of_permRep (List.getElem_mem hj) hσ)
    rw [← this]
    exact (Group.isUnit _).map (ρf a)
  have hrank : FpLA.rank f.1.field.p (origDim f) (origDim f) (JP.mat (jpOf f) j) = origDim f := by
    rw [FpLA.rank_eq, Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]
  have hmem : JP.mat (jpOf f) j ∈ JP.gens (jpOf f) f.1.gens.length := by
    simp only [JP.gens, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
    exact ⟨⟨j, hj, rfl⟩, hrank⟩
  have hu : IsUnit (matLin f.1.field.p (origDim f) (JP.mat (jpOf f) j)) :=
    hunit.map (Matrix.toLinAlgEquiv' : Matrix (Fin (origDim f)) (Fin (origDim f))
      (ZMod f.1.field.p) ≃ₐ[ZMod f.1.field.p] _).toMonoidHom
  exact ⟨hu.unit, Subgroup.subset_closure ⟨_, hmem, rfl⟩, rfl⟩

/-- Every element of the joint image is a word in the joint generator matrices. -/
theorem joint_gens_cases {g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p]
      Vec f.1.field.p (origDim f)}
    (hg : ∃ M ∈ JP.gens (jpOf f) f.1.gens.length, g = matLin f.1.field.p (origDim f) M) :
    ∃ j < f.1.gens.length, g = matLin f.1.field.p (origDim f) (JP.mat (jpOf f) j) := by
  obtain ⟨M, hM, rfl⟩ := hg
  simp only [JP.gens, List.mem_filter, List.mem_map, List.mem_range] at hM
  obtain ⟨⟨j, hj, rfl⟩, -⟩ := hM
  exact ⟨j, hj, rfl⟩

/-- **The block of an active factor is invariant under the joint image.** -/
theorem emb_invariant (hvd : vOf f ≤ origDim f) {a : ℕ} (ha : a < nmod f) (hka : kindOf f a = 0) :
    ∀ g ∈ HJ f, ∀ u ∈ LinearMap.range (emb f a (f.1.d a)),
      (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) u ∈
        LinearMap.range (emb f a (f.1.d a)) := by
  refine closure_invariant fun g hg => ?_
  obtain ⟨j, -, hj⟩ := joint_gens_cases hg
  rintro _ ⟨v, rfl⟩
  rw [hj, emb_gen hvd ha hka j rfl]
  exact LinearMap.mem_range_self _ _

/-- **The block of an active factor is irreducible under the joint image** when the factor is an
irreducible module of the group of the call (`IrredActive`). -/
theorem emb_irreducible (hvd : vOf f ≤ origDim f)
    {ρf : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
    (hρf : f.1.RepOK (decFp f.1.field.p) ρf) (hperm : PermsOK f.1.m f.1.gens)
    (hlen : f.1.reps.length = f.1.gens.length) {a : ℕ} (ha : a < nmod f) (hka : kindOf f a = 0)
    (hirr : ∀ W : Submodule (ZMod f.1.field.p) (Fin (f.1.d a) → ZMod f.1.field.p),
      (∀ h : f.1.H, W.map (Matrix.toLin' (ρf a h)) ≤ W) → W = ⊥ ∨ W = ⊤)
    (W : Submodule (ZMod f.1.field.p) (Vec f.1.field.p (origDim f)))
    (hW : W ≤ LinearMap.range (emb f a (f.1.d a)))
    (hWinv : ∀ g ∈ HJ f, ∀ w ∈ W,
      (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) w ∈ W) :
    W = ⊥ ∨ W = LinearMap.range (emb f a (f.1.d a)) := by
  set W' := W.comap (emb f a (f.1.d a))
  have hgen : ∀ σ (hσ : σ ∈ f.1.H), ∀ w ∈ W', ρf a ⟨σ, hσ⟩ *ᵥ w ∈ W' := by
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem σ hσ =>
      obtain ⟨l, hl, hσl⟩ := hσ
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
      intro w hw
      have := rep_gen hρf hlen ha hj hσl (Subgroup.subset_closure ⟨_, hl, hσl⟩)
      rw [this]
      show emb f a (f.1.d a) _ ∈ W
      rw [← emb_gen hvd ha hka j rfl]
      obtain ⟨g, hgH, hg⟩ := gen_mem hvd hρf hperm hlen hj
      rw [← hg]
      exact hWinv g hgH _ hw
    | one =>
      intro w hw
      have e : (⟨1, Subgroup.one_mem _⟩ : f.1.H) = 1 := rfl
      rw [e, map_one, Matrix.one_mulVec]; exact hw
    | mul σ τ hσ hτ ihσ ihτ =>
      intro w hw
      have e : (⟨σ * τ, Subgroup.mul_mem _ hσ hτ⟩ : f.1.H) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ := rfl
      rw [e, map_mul, ← Matrix.mulVec_mulVec]
      exact ihσ _ (ihτ w hw)
    | inv σ hσ ih =>
      have e : (⟨σ⁻¹, Subgroup.inv_mem _ hσ⟩ : f.1.H) = (⟨σ, hσ⟩ : f.1.H)⁻¹ := rfl
      rw [e]
      refine mulVec_mem_of_inv (A := ρf a ⟨σ, hσ⟩) ?_ ?_ ih
      · rw [← map_mul, mul_inv_cancel, map_one]
      · rw [← map_mul, inv_mul_cancel, map_one]
  have hW' : W' = ⊥ ∨ W' = ⊤ := hirr W' fun h => by
    rintro _ ⟨w, hw, rfl⟩
    exact hgen h.1 h.2 w hw
  have hmap : W'.map (emb f a (f.1.d a)) = W := by
    rw [Submodule.map_comap_eq, inf_eq_right.2 hW]
  rcases hW' with h | h
  · left; rw [← hmap, h, Submodule.map_bot]
  · right; rw [← hmap, h, Submodule.map_top]

/-! ### Kept factors -/

/-- The first part of `Kept`: the active factors `i` of `f'` sit at the active factors `κ i` of
`f`, with the same dimensions and generator matrices. -/
def KeptMap (f f' : CallSt) (κ : ℕ → ℕ) : Prop :=
  ∀ i < nmod f', kindOf f' i = 0 →
    κ i < nmod f ∧ kindOf f (κ i) = 0 ∧ f'.1.d i = f.1.d (κ i) ∧
    ∀ j < f.1.gens.length,
      decMat (decFp f.1.field.p) (f.1.d (κ i)) (f.1.d (κ i)) ((f'.1.reps.getD j []).getD i []) =
        decMat (decFp f.1.field.p) (f.1.d (κ i)) (f.1.d (κ i)) ((f.1.reps.getD j []).getD (κ i) [])

variable {f' : CallSt} {κ : ℕ → ℕ}
  {ρ' : (i : ℕ) → f'.1.H →* Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p)}

/-- A generator of the group of `f'` acts on a kept block as the joint generator matrix. -/
theorem kept_gen (hvd : vOf f ≤ origDim f) (hκ : KeptMap f f' κ) (hgens : f'.1.gens = f.1.gens)
    (hρ' : f'.1.RepOK (decFp f.1.field.p) ρ') (hlen' : f'.1.reps.length = f'.1.gens.length)
    {i : ℕ} (hi : i < nmod f') (hki : kindOf f' i = 0) {j : ℕ} (hj : j < f'.1.gens.length)
    {σ : Equiv.Perm (Fin f'.1.m)} (hσ : PermRep f'.1.m f'.1.gens[j] σ) (hσH : σ ∈ f'.1.H)
    (v : Fin (f'.1.d i) → ZMod f.1.field.p) :
    emb f (κ i) (f'.1.d i) (ρ' i ⟨σ, hσH⟩ *ᵥ v) =
      matLin f.1.field.p (origDim f) (JP.mat (jpOf f) j) (emb f (κ i) (f'.1.d i) v) := by
  obtain ⟨hκi, hkκ, hd, hrep⟩ := hκ i hi hki
  have hj' : j < f.1.gens.length := hgens ▸ hj
  have h1 := rep_gen hρ' hlen' hi hj hσ hσH
  have h2 := hrep j hj'
  rw [← hd] at h2
  rw [h1, h2, emb_gen hvd hκi hkκ j hd.symm]

/-- **Every element of the joint image acts on the kept blocks as an element of the group of
`f'`.** -/
theorem joint_to_call (hvd : vOf f ≤ origDim f) (hκ : KeptMap f f' κ) (hgens : f'.1.gens = f.1.gens)
    (hρ' : f'.1.RepOK (decFp f.1.field.p) ρ') (hperm' : PermsOK f'.1.m f'.1.gens)
    (hlen' : f'.1.reps.length = f'.1.gens.length) :
    ∀ g ∈ HJ f, ∃ h : f'.1.H, ∀ i < nmod f', kindOf f' i = 0 → ∀ v,
      emb f (κ i) (f'.1.d i) (ρ' i h *ᵥ v) =
        (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
          (emb f (κ i) (f'.1.d i) v) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨j, hj, hgj⟩ := joint_gens_cases hg
    have hj' : j < f'.1.gens.length := hgens ▸ hj
    obtain ⟨σ, hσ⟩ := hperm' _ (List.getElem_mem hj')
    have hσH : σ ∈ f'.1.H := Subgroup.subset_closure ⟨_, List.getElem_mem hj', hσ⟩
    refine ⟨⟨σ, hσH⟩, fun i hi hki v => ?_⟩
    rw [hgj, kept_gen hvd hκ hgens hρ' hlen' hi hki hj' hσ hσH]
  | one => exact ⟨1, fun i _ _ v => by rw [map_one, Matrix.one_mulVec]; rfl⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨h₁, hh₁⟩ := ih₁
    obtain ⟨h₂, hh₂⟩ := ih₂
    refine ⟨h₁ * h₂, fun i hi hki v => ?_⟩
    rw [map_mul, ← Matrix.mulVec_mulVec, hh₁ i hi hki, hh₂ i hi hki]; rfl
  | inv g _ ih =>
    obtain ⟨h, hh⟩ := ih
    refine ⟨h⁻¹, fun i hi hki v => ?_⟩
    have e := hh i hi hki (ρ' i h⁻¹ *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec] at e
    rw [e]
    exact (glin_inv_apply_apply g _).symm

/-- **Every element of the group of `f'` acts on the kept blocks as an element of the joint
image.** -/
theorem call_to_joint (hvd : vOf f ≤ origDim f) (hκ : KeptMap f f' κ)
    (hgens : f'.1.gens = f.1.gens) (hρ' : f'.1.RepOK (decFp f.1.field.p) ρ')
    (hlen' : f'.1.reps.length = f'.1.gens.length)
    {ρf : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
    (hρf : f.1.RepOK (decFp f.1.field.p) ρf) (hperm : PermsOK f.1.m f.1.gens)
    (hlen : f.1.reps.length = f.1.gens.length) :
    ∀ h : f'.1.H, ∃ g ∈ HJ f, ∀ i < nmod f', kindOf f' i = 0 → ∀ v,
      emb f (κ i) (f'.1.d i) (ρ' i h *ᵥ v) =
        (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
          (emb f (κ i) (f'.1.d i) v) := by
  rintro ⟨σ, hσ⟩
  induction hσ using Subgroup.closure_induction with
  | mem σ hσ =>
    obtain ⟨l, hl, hσl⟩ := hσ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    have hj' : j < f.1.gens.length := hgens ▸ hj
    obtain ⟨g, hgH, hg⟩ := gen_mem hvd hρf hperm hlen hj'
    refine ⟨g, hgH, fun i hi hki v => ?_⟩
    rw [hg]
    exact kept_gen hvd hκ hgens hρ' hlen' hi hki hj hσl _ v
  | one =>
    refine ⟨1, Subgroup.one_mem _, fun i _ _ v => ?_⟩
    have e : (⟨1, Subgroup.one_mem _⟩ : f'.1.H) = 1 := rfl
    rw [e, map_one, Matrix.one_mulVec]; rfl
  | mul σ τ hσ hτ ihσ ihτ =>
    obtain ⟨g₁, hg₁, hh₁⟩ := ihσ
    obtain ⟨g₂, hg₂, hh₂⟩ := ihτ
    refine ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂, fun i hi hki v => ?_⟩
    have e : (⟨σ * τ, Subgroup.mul_mem _ hσ hτ⟩ : f'.1.H) = ⟨σ, hσ⟩ * ⟨τ, hτ⟩ := rfl
    rw [e, map_mul, ← Matrix.mulVec_mulVec, hh₁ i hi hki, hh₂ i hi hki]; rfl
  | inv σ hσ ih =>
    obtain ⟨g, hg, hh⟩ := ih
    refine ⟨g⁻¹, Subgroup.inv_mem _ hg, fun i hi hki v => ?_⟩
    have e : (⟨σ⁻¹, Subgroup.inv_mem _ hσ⟩ : f'.1.H) = (⟨σ, hσ⟩ : f'.1.H)⁻¹ := rfl
    have e2 := hh i hi hki (ρ' i (⟨σ, hσ⟩ : f'.1.H)⁻¹ *ᵥ v)
    rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec] at e2
    rw [e, e2]
    exact (glin_inv_apply_apply g _).symm

end Call

end GroupIso.Deg2.R2bStruct
