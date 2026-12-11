import GroupIso.Prelim.QTMT
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The invariant flag of a degree-1 quotient tensor module

`lem:deg1-invariant-flag` (proof of `linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`).

* `lem_deg1_invariant_flag` (**`lem:deg1-invariant-flag`**), mathematical content: the subspaces
  `Q̃_j = (N ∩ Z_j) + P` (`deg1Flag`), where `Z_j` is the sum of the first `j` summands of `Z`
  (`Zsub`, `offset`), form an `H`-invariant chain from `P` to `N` whose successive quotients have
  dimension at most `d`. The paper's `Q_j = ((N ∩ Z_j) + P)/P` is `Q̃_j / P`, and
  `dim(Q_j/Q_{j-1}) = dim Q̃_j - dim Q̃_{j-1}`.

These statements were moved, unchanged, from `MTC/Deg1.lean`, so that the proof of `thm:deg1`
(`MTC/Alg/Deg1Red.lean`) can use them.
-/

namespace GroupIso.MTC

open Turing.MultiTapeTM Matrix

section Block

variable {K : Type*} [CommRing K]

theorem blockSum_natAdd_castAdd {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (k : Fin b) (l : Fin a) :
    blockSum A B (Fin.natAdd a k) (Fin.castAdd b l) = 0 := by
  simp [blockSum]

theorem blockSum_natAdd_natAdd {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (k l : Fin b) :
    blockSum A B (Fin.natAdd a k) (Fin.natAdd a l) = B k l := by
  simp [blockSum]

/-- The coordinate where the `j`-th summand of a tensor module starts:
`dim Z_j = ∑_{a < j} dim(summand a)`. -/
def offset (d : ℕ → ℕ) (Z : TensorShape) (j : ℕ) : ℕ := ((Z.take j).map (compDim d)).sum

theorem offset_zero (d : ℕ → ℕ) (Z : TensorShape) : offset d Z 0 = 0 := by simp [offset]

theorem offset_length (d : ℕ → ℕ) (Z : TensorShape) : offset d Z Z.length = shapeDim d Z := by
  simp [offset, shapeDim]

theorem offset_succ (d : ℕ → ℕ) (Z : TensorShape) {j : ℕ} (hj : j < Z.length) :
    offset d Z (j + 1) = offset d Z j + compDim d Z[j] := by
  rw [offset, offset, List.take_add_one, List.getElem?_eq_getElem hj, List.map_append,
    List.sum_append]
  simp

theorem offset_le_succ (d : ℕ → ℕ) (Z : TensorShape) (j : ℕ) :
    offset d Z j ≤ offset d Z (j + 1) := by
  by_cases hj : j < Z.length
  · rw [offset_succ d Z hj]; exact Nat.le_add_right _ _
  · rw [offset, offset, List.take_add_one, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
    simp

theorem offset_cons_succ (d : ℕ → ℕ) (c : Component) (Z : TensorShape) (j : ℕ) :
    offset d (c :: Z) (j + 1) = compDim d c + offset d Z j := by
  simp [offset]

/-- The tensor module matrix is block diagonal, so it is zero below the diagonal blocks: the
entries in rows of summands `≥ j` and columns of summands `< j` vanish. -/
theorem shapeMat_lower (p : ℕ) (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) :
    ∀ (Z : TensorShape) (j : ℕ) (k l : Fin (shapeDim d Z)),
      (l : ℕ) < offset d Z j → offset d Z j ≤ k → shapeMat p d M Z k l = 0
  | [], _, k, _, _, _ => k.elim0
  | c :: Z, 0, _, l, hl, _ => by simp [offset] at hl
  | c :: Z, j + 1, k, l, hl, hk => by
    rw [offset_cons_succ] at hl hk
    revert k l
    show ∀ k l : Fin (compDim d c + shapeDim d Z), (l : ℕ) < compDim d c + offset d Z j →
      compDim d c + offset d Z j ≤ k → blockSum (compMat p d M c) (shapeMat p d M Z) k l = 0
    intro k l hl hk
    induction k using Fin.addCases with
    | left k => simp at hk; omega
    | right k =>
      induction l using Fin.addCases with
      | left l => exact blockSum_natAdd_castAdd _ _ _ _
      | right l =>
        rw [blockSum_natAdd_natAdd]
        simp only [Fin.val_natAdd] at hl hk
        exact shapeMat_lower p d M Z j k l (by omega) (by omega)

end Block

section Coordinates

variable (K : Type*) [Field K]

/-- `Z_a`: the vectors supported on the first `a` coordinates. -/
def Zsub (D a : ℕ) : Submodule K (Fin D → K) where
  carrier := {z | ∀ k : Fin D, a ≤ k → z k = 0}
  add_mem' hz hw k hk := by simp [hz k hk, hw k hk]
  zero_mem' _ _ := rfl
  smul_mem' c z hz k hk := by simp [hz k hk]

variable {K}

theorem mem_Zsub {D a : ℕ} {z : Fin D → K} : z ∈ Zsub K D a ↔ ∀ k : Fin D, a ≤ k → z k = 0 :=
  Iff.rfl

theorem Zsub_mono {D a b : ℕ} (h : a ≤ b) : Zsub K D a ≤ Zsub K D b :=
  fun _ hz k hk => hz k (h.trans hk)

theorem Zsub_zero (D : ℕ) : Zsub K D 0 = ⊥ := by
  ext z
  simp only [mem_Zsub, zero_le, true_imp_iff, Submodule.mem_bot]
  exact ⟨fun h => funext h, fun h k => by rw [h]; rfl⟩

theorem Zsub_self (D : ℕ) : Zsub K D D = ⊤ := by
  ext z
  simp only [mem_Zsub, Submodule.mem_top, iff_true]
  intro k hk
  exact absurd k.2 (by omega)

/-- A matrix vanishing below the cut at `a` preserves `Z_a`. -/
theorem Zsub_map_le {D a : ℕ} (M : Matrix (Fin D) (Fin D) K)
    (hM : ∀ k l : Fin D, (l : ℕ) < a → a ≤ k → M k l = 0) :
    (Zsub K D a).map (Matrix.toLin' M) ≤ Zsub K D a := by
  rintro _ ⟨z, hz, rfl⟩ k hk
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : (l : ℕ) < a
  · rw [hM k l hl hk, zero_mul]
  · rw [hz l (Nat.le_of_not_lt hl), mul_zero]

/-- The coordinates `a, …, a + b - 1`. -/
def blockProj (D a b : ℕ) : (Fin D → K) →ₗ[K] (Fin b → K) :=
  LinearMap.pi fun i : Fin b =>
    if h : a + i < D then LinearMap.proj (⟨a + i, h⟩ : Fin D) else 0

/-- `dim(N ∩ Z_{a+b}) ≤ dim(N ∩ Z_a) + b`: the quotient `(N ∩ Z_{a+b})/(N ∩ Z_a)` embeds in
`Z_{a+b}/Z_a`, of dimension at most `b` (`lem:deg1-invariant-flag`). -/
theorem finrank_inf_Zsub_le {D : ℕ} (N : Submodule K (Fin D → K)) (a b : ℕ) :
    Module.finrank K ↥(N ⊓ Zsub K D (a + b)) ≤ Module.finrank K ↥(N ⊓ Zsub K D a) + b := by
  set A := N ⊓ Zsub K D (a + b)
  let f := blockProj (K := K) D a b ∘ₗ A.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hr : Module.finrank K (LinearMap.range f) ≤ b := by
    have := Submodule.finrank_le (LinearMap.range f)
    simpa using this
  have hk : Module.finrank K (LinearMap.ker f) ≤ Module.finrank K ↥(N ⊓ Zsub K D a) := by
    rw [← Submodule.finrank_map_subtype_eq A (LinearMap.ker f)]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨z, hzA⟩, hz, rfl⟩
    obtain ⟨hzN, hzZ⟩ := Submodule.mem_inf.1 hzA
    refine Submodule.mem_inf.2 ⟨hzN, fun k hk => ?_⟩
    by_cases hkb : (k : ℕ) < a + b
    · have h0 := congrFun (LinearMap.mem_ker.1 hz) ⟨k - a, by omega⟩
      simp only [f, LinearMap.comp_apply, Submodule.coe_subtype, blockProj, LinearMap.pi_apply,
        Pi.zero_apply] at h0
      have hlt : a + (k - a : ℕ) < D := by omega
      simp only [hlt, ↓reduceDIte, LinearMap.proj_apply] at h0
      have e : (⟨a + (k - a : ℕ), hlt⟩ : Fin D) = k := Fin.ext (by simp; omega)
      rwa [e] at h0
    · exact hzZ k (by omega)
  omega

/-- For `A' ≤ A`: `dim(A + P) - dim(A' + P) ≤ dim A - dim A'`. -/
theorem finrank_sup_le_of_le {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A A' : Submodule K V} (P : Submodule K V) (h : A' ≤ A) :
    Module.finrank K ↥(A ⊔ P) + Module.finrank K A' ≤
      Module.finrank K ↥(A' ⊔ P) + Module.finrank K A := by
  have e : A ⊔ P = A ⊔ (A' ⊔ P) := by
    rw [← sup_assoc, sup_eq_left.2 h]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A (A' ⊔ P)
  have h2 : Module.finrank K A' ≤ Module.finrank K ↥(A ⊓ (A' ⊔ P)) :=
    Submodule.finrank_mono (le_inf h le_sup_left)
  rw [e]
  omega

end Coordinates

section Deg1

variable (I : QTMTInst) {K : Type*} [Field K] (dec : FElt → K)

/-- `Q̃_j = (N ∩ Z_j) + P`, where `Z_j` is the sum of the first `j` summands of `Z`
(`lem:deg1-invariant-flag`). The paper's `Q_j` is `Q̃_j / P ≤ N / P`. -/
def deg1Flag (j : ℕ) : Submodule K (Fin I.D → K) :=
  (I.Nsp dec ⊓ Zsub K I.D (offset I.d I.shape j)) ⊔ I.Psp dec

/-- The dimension of a summand of a degree-`≤ 1` tensor module is at most
`d = ∑ dim V_i`, when `d ≥ 1` (`lem:deg1-invariant-flag`). -/
theorem compDim_le_of_deg1 {c : Component} (hc : c ∈ I.shape) (hdeg : I.shape.degree ≤ 1)
    (hfac : ∀ f ∈ c, f.idx < I.dims.length) (hd : 1 ≤ I.dims.sum) :
    compDim I.d c ≤ I.dims.sum := by
  have hlen := (TensorShape.length_le_degree hc).trans hdeg
  match c, hlen, hfac with
  | [], _, _ => simpa [compDim] using hd
  | [f], _, hfac =>
    have hf := hfac f (List.mem_singleton_self f)
    simp only [compDim, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      QTMTInst.d, List.getD_eq_getElem _ _ hf]
    exact List.le_sum_of_mem (List.getElem_mem hf)
  | _ :: _ :: _, h, _ => simp at h

/-- **`lem:deg1-invariant-flag`**, mathematical content. For an instance of
`def:QTMT-deg1` (a valid instance of degree at most `1`) with `d = ∑ dim V_i ≥ 1`, the subspaces
`Q̃_j = (N ∩ Z_j) + P`, `0 ≤ j ≤ t` (`t` the number of summands), satisfy

* `Q̃_0 = P` and `Q̃_t = N` (so `Q_0 = 0` and `Q_t = Q`);
* `Q̃_j ≤ Q̃_{j+1}`;
* each `Q̃_j` is invariant under the action of every `h ∈ H` on `Z` (so `L_h(Q_j) = Q_j`);
* `dim Q̃_{j+1} ≤ dim Q̃_j + d`, i.e. `dim(Q_{j+1}/Q_j) ≤ d`.

The polynomial-time computation of the `Q_j` is a step of `thm:deg1`. -/
theorem lem_deg1_invariant_flag (hV : I.ValidOver dec 1) (hd : 1 ≤ I.dims.sum)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K) (hρ : I.RepOK dec ρ) :
    deg1Flag I dec 0 = I.Psp dec ∧ deg1Flag I dec I.shape.length = I.Nsp dec ∧
      (∀ j, deg1Flag I dec j ≤ deg1Flag I dec (j + 1)) ∧
      (∀ j (h : I.H), (deg1Flag I dec j).map (Matrix.toLin' (I.L ρ h)) ≤ deg1Flag I dec j) ∧
      ∀ j < I.shape.length,
        Module.finrank K ↥(deg1Flag I dec (j + 1)) ≤
          Module.finrank K ↥(deg1Flag I dec j) + I.dims.sum := by
  refine ⟨?_, ?_, fun j => ?_, fun j h => ?_, fun j hj => ?_⟩
  · simp [deg1Flag, offset_zero, Zsub_zero]
  · rw [deg1Flag, offset_length, show shapeDim I.d I.shape = I.D from rfl, Zsub_self, inf_top_eq,
      sup_eq_left.2 hV.P_le_N]
  · exact sup_le_sup_right (inf_le_inf_left _ (Zsub_mono (offset_le_succ _ _ j))) _
  · obtain ⟨hN, hP⟩ := hV.invariant ρ hρ h
    have hZ := Zsub_map_le (K := K) (a := offset I.d I.shape j) (I.L ρ h)
      (fun k l hl hk => shapeMat_lower _ _ _ I.shape j k l hl hk)
    rw [deg1Flag, Submodule.map_sup]
    exact sup_le_sup ((Submodule.map_inf_le _).trans (inf_le_inf hN hZ)) hP
  · have hc := compDim_le_of_deg1 I (List.getElem_mem hj) hV.degree
      (hV.factors _ (List.getElem_mem hj)) hd
    have h1 := finrank_inf_Zsub_le (I.Nsp dec) (offset I.d I.shape j) (compDim I.d I.shape[j])
    rw [← offset_succ _ _ hj] at h1
    have h2 := finrank_sup_le_of_le (I.Psp dec)
      (inf_le_inf_left (I.Nsp dec) (Zsub_mono (K := K) (D := I.D) (offset_le_succ I.d I.shape j)))
    have h3 : Module.finrank K ↥((I.Nsp dec ⊓ Zsub K I.D (offset I.d I.shape (j + 1))) ⊔ I.Psp dec)
        ≤ Module.finrank K ↥((I.Nsp dec ⊓ Zsub K I.D (offset I.d I.shape j)) ⊔ I.Psp dec) +
          I.dims.sum := by omega
    exact h3

end Deg1

end GroupIso.MTC
