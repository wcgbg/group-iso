import GroupIso.ThreeTensor.TTI2.Deep.G2.Cast

/-!
# Step G2 for a bounded argument: dimensions, representations and actions of the presentation

Not a section of the paper (Step G2, `tensor:G2`, with `tensor:degree-two-exit`). For an instance `I` with `s ≥ 3` listed modules and an argument `k < 3`, the
underlying instance `presBase I k` of the presentation lists the module `k` again as module `s`:

* `presBase_d`: its module `i` has the dimension of the module `tau s k i` of `I`;
* `repJ`: a representation of `I` gives one of `presBase I k` (`repOK_repJ`), and the action on
  the ambient module `Z' = Z` is the same up to the cast of indices (`meq_L`);
* `presBase_D`: `dim Z' = dim Z`.
-/

namespace GroupIso.W10DeepG2

open Matrix
open GroupIso.ThreeTensor.TTI (rootShape)

/-- The module of the call listed as the module `i` of the presentation. -/
def tau (s k i : ℕ) : ℕ := if i = s then k else i

theorem tau_sub {s k i : ℕ} (hs : 3 ≤ s) (hi : i < 3) : tau s k (sub s k i) = i := by
  unfold tau sub
  by_cases h : i = k
  · simp [h]
  · have : i ≠ s := by omega
    simp [h, this]

theorem tau_lt {s k i : ℕ} (hk : k < s) (hi : i < s + 1) : tau s k i < s := by
  unfold tau
  split_ifs with h
  · exact hk
  · omega

theorem sub_lt {s k i : ℕ} (hs : 3 ≤ s) (hi : i < 3) : sub s k i < s + 1 := by
  unfold sub
  split_ifs <;> omega

section Basic

variable {I : QTMTInst} {k : ℕ}

theorem presBase_dims_length : (presBase I k).dims.length = I.dims.length + 1 := by
  simp

theorem presBase_d (i : ℕ) :
    (presBase I k).d i = I.d (tau I.dims.length k i) := by
  simp only [QTMTInst.d, tau]
  rcases lt_trichotomy i I.dims.length with h | h | h
  · have : i ≠ I.dims.length := by omega
    simp only [this, ↓reduceIte, List.getD_append _ _ _ _ h]
  · subst h
    simp
  · have : i ≠ I.dims.length := by omega
    simp only [this, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem presBase_d_sub (hs : 3 ≤ I.dims.length) {i : ℕ} (hi : i < 3) :
    (presBase I k).d (sub I.dims.length k i) = I.d i := by
  rw [presBase_d, tau_sub hs hi]

theorem presBase_d_s : (presBase I k).d I.dims.length = I.d k := by
  rw [presBase_d]
  simp [tau]

theorem presBase_dims_sum : (presBase I k).dims.sum = I.dims.sum + I.d k := by
  simp

theorem presBase_D (hsh : I.shape = rootShape) (hs : 3 ≤ I.dims.length) :
    (presBase I k).D = I.D := by
  have e1 : (presBase I k).D = (presBase I k).d (sub I.dims.length k 0) *
      ((presBase I k).d (sub I.dims.length k 1) * ((presBase I k).d (sub I.dims.length k 2) * 1))
        + 0 := rfl
  have e2 : I.D = I.d 0 * (I.d 1 * (I.d 2 * 1)) + 0 := by rw [QTMTInst.D, hsh]; rfl
  rw [e1, e2, presBase_d_sub hs (by norm_num : 0 < 3), presBase_d_sub hs (by norm_num : 1 < 3),
    presBase_d_sub hs (by norm_num : 2 < 3)]

theorem getD_map_lt {α β : Type*} (f : α → β) (l : List α) (d : β) (d' : α) {j : ℕ}
    (hj : j < l.length) : (l.map f).getD j d = f (l.getD j d') := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

theorem repK_getD {r : List FMat} {s : ℕ} (hr : r.length = s) {i : ℕ} (hi : i < s + 1) :
    (repK k r).getD i [] = r.getD (tau s k i) [] := by
  unfold repK tau
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
  · have : i ≠ s := by omega
    simp only [this, ↓reduceIte]
    rw [List.getD_append _ _ _ _ (by omega)]
  · subst h
    simp only [↓reduceIte]
    rw [List.getD_append_right _ _ _ _ (by omega), hr, Nat.sub_self]
    rfl

end Basic

/-! ### Representations -/

section Rep

variable {I : QTMTInst} {k : ℕ} {K : Type*} [CommRing K]

/-- **The representation of the presentation** from a representation `ρ` of the call: the
module `i` of the presentation is the module `tau s k i` of the call. -/
noncomputable def repJ (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K) (i : ℕ) :
    (presBase I k).H →* Matrix (Fin ((presBase I k).d i)) (Fin ((presBase I k).d i)) K :=
  castHom (presBase_d i).symm (ρ (tau I.dims.length k i))

theorem repOK_repJ {dec : FElt → K} (hk : k < I.dims.length) (hlen : I.reps.length = I.gens.length)
    (hwf : ∀ r ∈ I.reps, r.length = I.dims.length)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K} (hρ : I.RepOK dec ρ) :
    (presBase I k).RepOK dec (repJ ρ) := by
  intro i hi j hj σ hσ
  rw [presBase_dims_length] at hi
  have hti := tau_lt hk hi
  have e := hρ _ hti j hj σ hσ
  have hjr : j < I.reps.length := hlen ▸ hj
  rw [getD_map_lt _ _ _ [] hjr] at e
  have e2 : ((presBase I k).reps.map fun r => decMat dec ((presBase I k).d i)
      ((presBase I k).d i) (r.getD i [])).getD j 1 = decMat dec ((presBase I k).d i)
      ((presBase I k).d i) ((I.reps.getD j []).getD (tau I.dims.length k i) []) := by
    change ((I.reps.map (repK k)).map fun r => decMat dec ((presBase I k).d i)
      ((presBase I k).d i) (r.getD i [])).getD j 1 = _
    rw [List.map_map, getD_map_lt _ _ _ [] hjr, Function.comp_apply,
      repK_getD (hwf _ (by rw [List.getD_eq_getElem _ _ hjr]; exact List.getElem_mem hjr)) hi]
  rw [e2]
  ext a b
  exact congrFun (congrFun e (Fin.cast (presBase_d i) a)) (Fin.cast (presBase_d i) b)

theorem meq_L (hsh : I.shape = rootShape) (hs : 3 ≤ I.dims.length)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K) (h : I.H) :
    MEq (I.L ρ h) ((presBase I k).L (repJ ρ) h) := by
  have hf : ∀ i < 3, MEq (ρ i h) (repJ (I := I) (k := k) ρ (sub I.dims.length k i) h) :=
    fun i hi => (meq_of_idx (fun i => ρ i h) (tau_sub hs hi).symm).trans (meq_castHom _ _ _)
  refine (shapeMat_meq_of_eq _ _ _ hsh).trans (shapeMat_meq _ ?_)
  simp only [rootShape, presBase, presShape, List.forall₂_cons, List.forall₂_nil_left_iff,
    and_true]
  exact ⟨⟨rfl, rfl, hf 0 (by norm_num)⟩, ⟨rfl, rfl, hf 1 (by norm_num)⟩,
    ⟨rfl, rfl, hf 2 (by norm_num)⟩⟩

end Rep

end GroupIso.W10DeepG2
