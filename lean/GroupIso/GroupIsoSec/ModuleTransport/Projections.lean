import GroupIso.GroupIsoSec.ModuleTransport.Decomp
import GroupIso.GroupIsoSec.ModuleTransport.Elim

/-!
# The projections onto the simple summands

`group:matching-sums-simple-modules`, in the proof of `group:module-transport`. From the decomposition of
`Decomp.lean` (a basis `B` of `F_p^a` with labels), the projections onto the summands are
`e_i = P D_i P⁻¹`, where `P` has the basis as columns and `D_i` is the diagonal indicator of the
label `i`. They form a decomposition into simple submodules in the sense of `Idem`
(`idem_of_decomp`). `projL` computes them as lists.
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Module Turing.MultiTapeTM GroupIso.CayleyTable

/-- The label at a position. -/
def labAt (labs : List ℕ) (t : ℕ) : ℕ := labs.getD t 0

/-- The diagonal indicator of the label `i`. -/
def diagLab (a : ℕ) (labs : List ℕ) (i : ℕ) : FMat :=
  (List.range a).map fun s => (List.range a).map fun t =>
    if s == t && labAt labs t == i then [1] else [0]

/-- The projection `P D_i P⁻¹` onto the `i`-th summand. -/
def projL (p a : ℕ) (B : List FVec) (labs : List ℕ) (i : ℕ) : FMat :=
  matMulF p a (matMulF p a (colsToMat a B) (diagLab a labs i)) (invL p a (colsToMat a B))

section Semantics

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

/-- The label of a basis position. -/
def labOf {a : ℕ} (labs : List ℕ) (t : Fin a) : ℕ := labs.getD t 0

/-- The diagonal indicator, as a matrix. -/
noncomputable def dMat (a : ℕ) (labs : List ℕ) (i : ℕ) : Matrix (Fin a) (Fin a) (ZMod p) :=
  Matrix.diagonal fun t => if labOf labs t = i then 1 else 0

theorem diagLab_dec (a : ℕ) (labs : List ℕ) (i : ℕ) :
    (M[a] (diagLab a labs i)) = dMat a labs i := by
  ext s t
  simp only [decMat_apply, diagLab, dMat, Matrix.diagonal_apply]
  rw [velt_mat a _ s.2 t.2]
  by_cases h : s = t
  · subst h
    rw [ite_eq_left rfl]
    by_cases h' : labOf labs s = i
    · have hc : ((s : ℕ) == s && labAt labs s == i) = true := by
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact ⟨rfl, h'⟩
      rw [ite_eq_left hc, ite_eq_left h']
      simp
    · have hc : ¬ (((s : ℕ) == s && labAt labs s == i) = true) := by
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]; exact fun h'' => h' h''.2
      rw [ite_eq_right hc, ite_eq_right h']
      simp
  · have hc : ¬ (((s : ℕ) == t && labAt labs t == i) = true) := by
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      exact fun h'' => h (Fin.ext h''.1)
    rw [ite_eq_right hc, ite_eq_right h]
    simp

theorem dMat_mul (a : ℕ) (labs : List ℕ) (i j : ℕ) :
    dMat (p := p) a labs i * dMat a labs j = if i = j then dMat a labs i else 0 := by
  simp only [dMat, Matrix.diagonal_mul_diagonal]
  split_ifs with h
  · subst h; congr 1; funext t; split_ifs <;> simp
  · ext s t
    simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; exact h (h2.symm.trans h3)) | simp

/-- The setting: a decomposition of `F_p^a` from the running sum. -/
structure DecompData {G : Type*} [Monoid G] (a : ℕ) (θ : G →* Matrix (Fin a) (Fin a) (ZMod p))
    (B : List FVec) (labs : List ℕ) (n : ℕ) : Prop where
  len : B.length = a
  labLen : labs.length = a
  li : LinearIndependent (ZMod p) fun t : Fin B.length => V[a] B[t]
  lab : ∀ l ∈ labs, l < n
  simple : ∀ i < n, IsSimpleSub θ (blockSpan p a B labs i)

variable {G : Type*} [Monoid G] {a : ℕ} {θ : G →* Matrix (Fin a) (Fin a) (ZMod p)}
  {B : List FVec} {labs : List ℕ} {n : ℕ}

theorem DecompData.labOf_lt (h : DecompData a θ B labs n) (t : Fin a) : labOf labs t < n := by
  unfold labOf
  rw [List.getD_eq_getElem _ _ (by rw [h.labLen]; exact t.2)]
  exact h.lab _ (List.getElem_mem _)

theorem DecompData.col (h : DecompData a θ B labs n) (t : Fin a) :
    (fun k => (M[a] (colsToMat a B)) k t) = V[a] B[(t : ℕ)]'(by rw [h.len]; exact t.2) := by
  funext k
  rw [decMat_colsToMat, List.getD_eq_getElem _ _ (by rw [h.len]; exact t.2)]

theorem DecompData.mulVec_single (h : DecompData a θ B labs n) (t : Fin a) :
    (M[a] (colsToMat a B)) *ᵥ Pi.single t 1 = V[a] B[(t : ℕ)]'(by rw [h.len]; exact t.2) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [decMat_colsToMat, List.getD_eq_getElem _ _ (by rw [h.len]; exact t.2)]

theorem DecompData.isUnit (h : DecompData a θ B labs n) : IsUnit (M[a] (colsToMat a B)) := by
  rw [← Matrix.linearIndependent_col_iff_isUnit]
  have heq : (M[a] (colsToMat a B)).col =
      (fun t : Fin B.length => V[a] B[t]) ∘ Fin.cast h.len.symm := by
    funext t k
    show (M[a] (colsToMat a B)) k t = _
    rw [decMat_colsToMat, List.getD_eq_getElem _ _ (by rw [h.len]; exact t.2)]
    rfl
  rw [heq]
  exact h.li.comp _ (Fin.cast_injective _)

/-- Membership in the span of the columns with label `c`. -/
theorem DecompData.mem_blockSpan (h : DecompData a θ B labs n) {c : ℕ} {v : Fin a → ZMod p}
    (hv : v ∈ blockSpan p a B labs c) : ∃ x : Fin a → ZMod p,
      (∀ t, labOf labs t ≠ c → x t = 0) ∧ v = (M[a] (colsToMat a B)) *ᵥ x := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨t, ht, rfl⟩ := hw
    let t' : Fin a := ⟨t, h.len ▸ t.2⟩
    refine ⟨Pi.single t' 1, fun s hs => ?_, ?_⟩
    · rw [Pi.single_apply, ite_eq_right]
      rintro rfl
      exact hs ht
    · rw [h.mulVec_single t']
      rfl
  | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c₁, hc₁, rfl⟩ := hx
    obtain ⟨c₂, hc₂, rfl⟩ := hy
    exact ⟨c₁ + c₂, fun t ht => by simp [hc₁ t ht, hc₂ t ht], by rw [Matrix.mulVec_add]⟩
  | smul r x _ hx =>
    obtain ⟨c₁, hc₁, rfl⟩ := hx
    exact ⟨r • c₁, fun t ht => by simp [hc₁ t ht], by rw [Matrix.mulVec_smul]⟩

/-- The projections onto the summands. -/
noncomputable def projs (B : List FVec) (labs : List ℕ) (n : ℕ) :
    Fin n → Matrix (Fin a) (Fin a) (ZMod p) := fun i =>
  (M[a] (colsToMat a B)) * dMat a labs i * (M[a] (colsToMat a B))⁻¹

theorem projL_dec (B : List FVec) (labs : List ℕ) (n : ℕ) (hP : IsUnit (M[a] (colsToMat a B)))
    (i : Fin n) : (M[a] (projL p a B labs i)) = projs (a := a) B labs n i := by
  rw [projL, matMulF_dec, matMulF_dec, diagLab_dec, (invL_dec a _ hP).1]
  rfl

/-- **The projections form a decomposition into simple submodules.** -/
theorem idem_of_decomp (h : DecompData a θ B labs n) : Idem θ (projs (a := a) B labs n) := by
  set P := M[a] (colsToMat a B)
  have hP := h.isUnit
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have hPP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
  have hPP' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
  -- the action is block diagonal in the basis
  have hblock : ∀ q (s t : Fin a), labOf labs s ≠ labOf labs t → (P⁻¹ * θ q * P) s t = 0 := by
    intro q s t hst
    have hcol : (V[a] B[(t : ℕ)]'(by rw [h.len]; exact t.2)) ∈
        blockSpan p a B labs (labOf labs t) :=
      Submodule.subset_span ⟨⟨t, by rw [h.len]; exact t.2⟩, rfl, rfl⟩
    have hθ := (h.simple _ (h.labOf_lt t)).1 q _ hcol
    obtain ⟨x, hx, hxv⟩ := h.mem_blockSpan hθ
    have key : (P⁻¹ * θ q * P) *ᵥ Pi.single t 1 = x := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [h.mulVec_single t, hxv, Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]
    have := congrFun key s
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    rw [this, hx s hst]
  refine ⟨fun i j => ?_, ?_, fun i q => ?_, fun i => ?_⟩
  · simp only [projs]
    calc P * dMat a labs i * P⁻¹ * (P * dMat a labs j * P⁻¹)
        = P * (dMat a labs i * dMat a labs j) * P⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P⁻¹ P, hPP, Matrix.one_mul]
      _ = _ := by
          rw [dMat_mul]
          by_cases hij : i = j
          · rw [ite_eq_left (congrArg Fin.val hij), ite_eq_left hij]
          · rw [ite_eq_right (fun h' => hij (Fin.ext h')), ite_eq_right hij, Matrix.mul_zero,
              Matrix.zero_mul]
  · have hsum : ∑ i : Fin n, dMat (p := p) a labs i = 1 := by
      ext s t
      simp only [Matrix.sum_apply, dMat, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hst : s = t
      · subst hst
        simp only [ite_true]
        rw [Finset.sum_eq_single ⟨labOf labs s, h.labOf_lt s⟩]
        · simp
        · intro b _ hb
          rw [ite_eq_right (fun h' => hb (Fin.ext h'.symm))]
        · simp
      · simp [hst]
    simp only [projs]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, Matrix.mul_one, hPP']
  · simp only [projs]
    have hD : dMat a labs i * (P⁻¹ * θ q * P) = (P⁻¹ * θ q * P) * dMat a labs i := by
      ext s t
      simp only [dMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hst : labOf labs s = labOf labs t
      · rw [hst]; ring
      · rw [hblock q s t hst]; ring
    calc P * dMat a labs i * P⁻¹ * θ q
        = P * (dMat a labs i * (P⁻¹ * θ q * P)) * P⁻¹ := by
          simp only [Matrix.mul_assoc]; rw [hPP', Matrix.mul_one]
      _ = P * ((P⁻¹ * θ q * P) * dMat a labs i) * P⁻¹ := by rw [hD]
      _ = θ q * (P * dMat a labs i * P⁻¹) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P⁻¹, hPP', Matrix.one_mul]
  · -- the range is the span of the columns with label `i`
    have hrange : LinearMap.range (Matrix.toLin' (projs (a := a) B labs n i)) =
        blockSpan p a B labs i := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        rw [Matrix.toLin'_apply]
        simp only [projs]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        set x := P⁻¹ *ᵥ v
        have : dMat a labs i *ᵥ x = ∑ t : Fin a, (if labOf labs t = i then x t else 0) •
            Pi.single t 1 := by
          funext s
          simp only [dMat, Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply,
            Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
          split_ifs <;> ring
        rw [this, Matrix.mulVec_sum]
        refine Submodule.sum_mem _ fun t _ => ?_
        rw [Matrix.mulVec_smul]
        split_ifs with ht
        · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨t, by rw [h.len]; exact t.2⟩,
            ht, ?_⟩)
          exact h.mulVec_single t
        · rw [zero_smul]; exact Submodule.zero_mem _
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨t, ht, rfl⟩
        let t' : Fin a := ⟨t, h.len ▸ t.2⟩
        refine ⟨V[a] B[t], ?_⟩
        rw [Matrix.toLin'_apply]
        simp only [projs]
        have hcolt : (V[a] B[t]) = P *ᵥ Pi.single t' 1 := (h.mulVec_single t').symm
        rw [hcolt, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hPP, Matrix.mul_one,
          ← Matrix.mulVec_mulVec]
        congr 1
        funext s
        simp only [dMat, Matrix.mulVec_diagonal, Pi.single_apply]
        split_ifs with h1 h2 <;> simp_all [labOf, t']
    rw [hrange]
    exact h.simple i i.2

end Semantics

end GroupIso.GroupIsoSec.ModAlg
