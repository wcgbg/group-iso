import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.Spec
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Main

/-!
# The patterns with at least two pairs: the explicitly tested domain

The final branch of the self-dual and mixed general-linear patterns of `tensor:affine-reduction`
(`tensor:affine-reduction`: "The source belongs to the explicitly tested domain `Ω` in Lemma
`tensor:scalar-pairing-extraction` or its mixed general-linear or one-pair version. Test the
target as well. The domain is preserved by the whole `H`-action and by all `J(Z)`-translations,
so failure of the target test proves emptiness. Otherwise compute `s(x)` and `s(y)`"), on the
comparison `W9Deep.tCall C f` of a call `f` on which Step G7 runs.

For each paired pair, with slices along the remaining argument `i` (`B_i ≠ 0`), the domain
`Ω_i = {t : every mark ξ has a scalar c ∈ 𝕂 with 3 defect(t(ξ) - c N₀) < d_j}` measures the
operators modulo the insertions of the other pairs (`W18Paired.Om2`, the projected operators of
`tensor:projected-pairing-contractions`, `tensor:removing-pairing-terms-from-marked-contractions`, `tensor:projected-pairing-contractions`), and `π_i(t)` is the tensor with
slices `c_t(e_k) N₀` (`W18Paired.piT2`, the orientation `i` of the scalar values
`ℓ_{i,j}` of `tensor:scalar-pairing-extraction`). The domain is
`Ω = ⋂_{B_i ≠ 0} Ω_i` and `π = Σ_{B_i ≠ 0} π_i` (the three orientations, `tensor:scalar-pairing-extraction`; the laws `(tensor:g7-constructed-extraction)`, `tensor:g7-constructed-extraction`).

* `domI_act`, `domI_add`, `piI_mem`: the laws for one orientation (an element `J₀ + J₁ + J₂` of
  `J(Z)`, `J_k` in the span of the insertions at `k`, shifts `π_i` by `J_i`);
* `extM C g`: the output `(none, [y ∈ Ω], π(x), π(y))`; `extM_ok`: if the source lies in `Ω`
  (`inOmM`), it meets `W16Pair.ExtOK`;
* `emptyM_ok`: if the target lies in `Ω` and the source does not, the transporter is empty.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Paired

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1 tCall jPart jBasis zDim)
open GroupIso.W10Deep (jSpan)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W14G7P (AltOut AltOK G7Charge)
open GroupIso.W11DeepT (locOf)
open GroupIso.W16Pair (ExtOut ExtOK DomOK pairB)
open GroupIso.W15Alt (emptyOut)
open GroupIso.W16Jz (commSub)
open GroupIso.Deg2.Alg2.FpA (vel md cast_md)
open GroupIso.W17Bal (Ten slcN unslcN slcN_L D_eq slcN_add slcN_smul InJ slcN_insV vmat_mem
  unslcN_slcN slcN_unslcN slcN_injective unslcN_add eta0 Setting setup emptyExt jPart_nil)

/-! ### The test and the output -/

/-- The scalar pairing parameter of the orientation `i`, zero if `B_i = 0`. -/
noncomputable def piEnt (C : ℕ) (I : QTMTInst) (i : ℕ) (t : FVec) (z : ℕ) : ℕ :=
  if pairB C I i then vel (piLP C I i t) z else 0

/-- **The test of the domain**: `t ∈ Ω_i` for every `i` with `B_i ≠ 0`. -/
noncomputable def inOmM (C : ℕ) (I : QTMTInst) (t : FVec) : Bool :=
  (!pairB C I 0 || inOmP C I 0 t) && (!pairB C I 1 || inOmP C I 1 t) &&
    (!pairB C I 2 || inOmP C I 2 t)

/-- **The scalar pairing parameter** `π(t) = Σ_{B_i ≠ 0} π_i(t)`. -/
noncomputable def piLM (C : ℕ) (I : QTMTInst) (t : FVec) : FVec :=
  (List.range (zDim I)).map fun z =>
    [md I.field.p (piEnt C I 0 t z + piEnt C I 1 t z + piEnt C I 2 t z)]

/-- **The output of the explicitly tested domain**: the target test and the scalar pairing
parameters `π(x)`, `π(y)`. -/
noncomputable def extM (C : ℕ) (g : CallSt) : ExtOut :=
  (none, inOmM C g.1 g.1.y, piLM C g.1 g.1.x, piLM C g.1 g.1.y)

/-! ### One orientation -/

section One

variable {R : TRoot} {C : ℕ} {g : CallSt} [Fact g.1.field.p.Prime]
  (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p))

/-- The pairing `N₀` of the orientation `i`. -/
noncomputable abbrev nZ (C : ℕ) (g : CallSt) [Fact g.1.field.p.Prime] (i : ℕ) :
    Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othL i))) (ZMod g.1.field.p) :=
  vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))

/-- **The domain `Ω_i` of the orientation `i`.** -/
def domI (C : ℕ) (i : ℕ) : Set (Fin g.1.D → ZMod g.1.field.p) :=
  {t | slcN g.1.d i t ∈ Om2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
    (nZ C g i)}

/-- **The map `π_i` of the orientation `i`.** -/
noncomputable def piI (C : ℕ) (i : ℕ) (t : Fin g.1.D → ZMod g.1.field.p) :
    Fin g.1.D → ZMod g.1.field.p :=
  unslcN g.1.d i g.1.D (piT2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i))
    (nZ C g i) (slcN g.1.d i t))

theorem sum3_split {V : Type*} [AddCommGroup V] {i : ℕ} (hi : i < 3) (J : ℕ → V) :
    J 0 + J 1 + J 2 = J i + (J (othJ i) + J (othL i)) := by
  interval_cases i <;> simp [othJ, othL] <;> abel

variable {ρ} (hg : TInv R g) (hC : lcC1 ≤ C) (hρ : g.1.RepOK (decFp g.1.field.p) ρ)
  (hirr : ∀ k < 3, IrredArg g k) {i : ℕ} (hi : i < 3)
include hg hC hρ hirr hi

/-- The slices along `i` of the insertions at `i` are invariant pairings. -/
theorem inJ_of_jZ {t : Fin g.1.D → ZMod g.1.field.p} (ht : t ∈ jZ C g i) :
    InJ (ρ (othJ i)) (ρ (othL i)) (Dh C g ρ) (slcN g.1.d i t) := by
  have hD : g.1.D = g.1.d 0 * g.1.d 1 * g.1.d 2 := D_eq hg.shape
  refine Submodule.span_induction (p := fun t _ =>
    InJ (ρ (othJ i)) (ρ (othL i)) (Dh C g ρ) (slcN g.1.d i t)) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨v, hv, rfl⟩ k
    obtain ⟨η, hη, hv'⟩ := List.mem_flatMap.1 hv
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv'
    rw [slcN_insV hD hi η k]
    split_ifs
    · exact vmat_mem hg hC hρ hirr hη
    · exact Submodule.zero_mem _
  · intro k; rw [slcN_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy k; rw [slcN_add]; exact Submodule.add_mem _ (hx k) (hy k)
  · intro c x _ hx k; rw [slcN_smul]; exact Submodule.smul_mem _ _ (hx k)

omit hg hC hρ hirr in
/-- The slices along `i` of the insertions at the other arguments are insertions of the other
pairs. -/
theorem oth_of_jZ {i' : ℕ} (hi' : i' < 3) (hne : i' ≠ i) {t : Fin g.1.D → ZMod g.1.field.p}
    (ht : t ∈ jZ C g i') :
    Oth (jSl C g i (othL i)) (jSl C g i (othJ i)) (slcN g.1.d i t) := by
  rcases other_cases hi hi' hne with e | e
  · subst e; exact oth_of_j ⟨t, ht, rfl⟩
  · subst e; exact oth_of_l ⟨t, ht, rfl⟩

variable (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i)) (nZ C g i))
include hS

/-- **The domain and the map of one orientation are equivariant.** -/
theorem domI_act {t : Fin g.1.D → ZMod g.1.field.p} (ht : t ∈ domI ρ C i) (h : g.1.H) :
    g.1.L ρ h *ᵥ t ∈ domI ρ C i ∧ piI ρ C i (g.1.L ρ h *ᵥ t) = g.1.L ρ h *ᵥ piI ρ C i t := by
  have hD := D_eq hg.shape
  have hJl : ∀ h, ∀ T ∈ jSl C g i (othL i),
      GroupIso.W17Bal.act (ρ i) (ρ (othJ i)) (ρ (othL i)) h T ∈ jSl C g i (othL i) :=
    fun h T hT => jSl_act hg hC hρ hirr hi (GroupIso.W16Jz.othL_lt' i) h hT
  have hJj : ∀ h, ∀ T ∈ jSl C g i (othJ i),
      GroupIso.W17Bal.act (ρ i) (ρ (othJ i)) (ρ (othL i)) h T ∈ jSl C g i (othJ i) :=
    fun h T hT => jSl_act hg hC hρ hirr hi (GroupIso.W16Jz.othJ_lt' i) h hT
  have hL : ∀ u, slcN g.1.d i (g.1.L ρ h *ᵥ u) =
      GroupIso.W17Bal.act (ρ i) (ρ (othJ i)) (ρ (othL i)) h (slcN g.1.d i u) :=
    fun u => slcN_L hg.shape hi ρ h u
  refine ⟨?_, slcN_injective hi hD ?_⟩
  · show slcN g.1.d i (g.1.L ρ h *ᵥ t) ∈
      Om2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
    rw [hL]; exact om2_act hS hJl hJj ht h
  · rw [piI, slcN_unslcN hi hD, hL, hL, piI, slcN_unslcN hi hD, piT2_act hS hJl hJj ht h]

/-- **The domain of one orientation is preserved by `J(Z)`, and `π_i` shifts by the component
at `i`.** -/
theorem domI_add {t : Fin g.1.D → ZMod g.1.field.p} (ht : t ∈ domI ρ C i)
    (J : ℕ → Fin g.1.D → ZMod g.1.field.p) (hJ : ∀ k < 3, J k ∈ jZ C g k) :
    t + (J 0 + J 1 + J 2) ∈ domI ρ C i ∧
      piI ρ C i (t + (J 0 + J 1 + J 2)) = piI ρ C i t + J i := by
  have hD := D_eq hg.shape
  have e : slcN g.1.d i (t + (J 0 + J 1 + J 2)) =
      slcN g.1.d i t + (slcN g.1.d i (J i) + slcN g.1.d i (J (othJ i) + J (othL i))) := by
    rw [sum3_split hi J, slcN_add, slcN_add]
  have h₁ := inJ_of_jZ hg hC hρ hirr hi (hJ i hi)
  have h₂ : Oth (jSl C g i (othL i)) (jSl C g i (othJ i))
      (slcN g.1.d i (J (othJ i) + J (othL i))) := by
    rw [slcN_add]
    have hj := GroupIso.W16Jz.othJ_lt' i
    have hl := GroupIso.W16Jz.othL_lt' i
    exact (othSub _ _).add_mem
      (oth_of_jZ hi hj (by interval_cases i <;> simp [othJ]) (hJ _ hj))
      (oth_of_jZ hi hl (by interval_cases i <;> simp [othL]) (hJ _ hl))
  refine ⟨?_, ?_⟩
  · show slcN g.1.d i (t + (J 0 + J 1 + J 2)) ∈
      Om2 (Dh C g ρ) (ρ (othJ i)) (jSl C g i (othL i)) (jSl C g i (othJ i)) (nZ C g i)
    rw [e]; exact om2_addJ hS ht ⟨_, _, h₁, h₂, rfl⟩
  · rw [piI, e, piT2_addJ hS ht h₁ h₂, unslcN_add, unslcN_slcN hi hD]
    rfl

/-- **`π_i` takes values in `J(Z)`.** -/
theorem piI_mem {t : Fin g.1.D → ZMod g.1.field.p} (ht : t ∈ domI ρ C i) :
    piI ρ C i t ∈ jSpan C g := by
  have hD := D_eq hg.shape
  refine jSpan_of_inJ hg hC hρ hirr hi _ ?_
  rw [piI, slcN_unslcN hi hD]
  exact piT2_inJ hS ht

/-- **The test of `Ω_i`.** -/
theorem inOmP_iff' (t : FVec) :
    inOmP C g.1 i t = true ↔ decVec (decFp g.1.field.p) g.1.D t ∈ domI ρ C i :=
  inOmP_iff hg hi hC hρ hirr hS t

/-- **The listed `π_i`.** -/
theorem decVec_piLP' (t : FVec) (ht : decVec (decFp g.1.field.p) g.1.D t ∈ domI ρ C i) :
    decVec (decFp g.1.field.p) g.1.D (piLP C g.1 i t) =
      piI ρ C i (decVec (decFp g.1.field.p) g.1.D t) :=
  decVec_piLP hg hi hC hρ hirr hS t ht

end One

/-! ### All orientations -/

section All

variable {R : TRoot} {C : ℕ} {g : CallSt} [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}

/-- **The domain** `Ω = ⋂_{B_i ≠ 0} Ω_i`. -/
def domM (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p))
    (C : ℕ) : Set (Fin g.1.D → ZMod g.1.field.p) :=
  {t | ∀ i < 3, pairB C g.1 i = true → t ∈ domI ρ C i}

/-- The map of the orientation `i`, zero if `B_i = 0`. -/
noncomputable def piC (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
    (ZMod g.1.field.p)) (C i : ℕ) (t : Fin g.1.D → ZMod g.1.field.p) :
    Fin g.1.D → ZMod g.1.field.p :=
  if pairB C g.1 i then piI ρ C i t else 0

/-- **The map** `π = Σ_{B_i ≠ 0} π_i`. -/
noncomputable def piM (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
    (ZMod g.1.field.p)) (C : ℕ) (t : Fin g.1.D → ZMod g.1.field.p) :
    Fin g.1.D → ZMod g.1.field.p :=
  piC ρ C 0 t + piC ρ C 1 t + piC ρ C 2 t

variable (hg : TInv R g) (hC : lcC1 ≤ C) (hρ : g.1.RepOK (decFp g.1.field.p) ρ)
  (hirr : ∀ k < 3, IrredArg g k)
  (hS : ∀ i < 3, pairB C g.1 i = true → Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i)) (nZ C g i))
include hg hC hρ hirr hS

theorem piC_act {t : Fin g.1.D → ZMod g.1.field.p} (ht : t ∈ domM ρ C) (h : g.1.H) {i : ℕ}
    (hi : i < 3) : piC ρ C i (g.1.L ρ h *ᵥ t) = g.1.L ρ h *ᵥ piC ρ C i t := by
  unfold piC
  by_cases hp : pairB C g.1 i = true
  · simp only [hp, ↓reduceIte]
    exact (domI_act hg hC hρ hirr hi (hS i hi hp) (ht i hi hp) h).2
  · simp only [Bool.not_eq_true] at hp
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    rw [Matrix.mulVec_zero]

/-- **The domain and the map are equivariant.** -/
theorem domM_act {t : Fin g.1.D → ZMod g.1.field.p} (ht : t ∈ domM ρ C) (h : g.1.H) :
    g.1.L ρ h *ᵥ t ∈ domM ρ C ∧ piM ρ C (g.1.L ρ h *ᵥ t) = g.1.L ρ h *ᵥ piM ρ C t := by
  refine ⟨fun i hi hp => (domI_act hg hC hρ hirr hi (hS i hi hp) (ht i hi hp) h).1, ?_⟩
  rw [piM, piM, piC_act hg hC hρ hirr hS ht h (by norm_num : 0 < 3),
    piC_act hg hC hρ hirr hS ht h (by norm_num : 1 < 3),
    piC_act hg hC hρ hirr hS ht h (by norm_num : 2 < 3), Matrix.mulVec_add, Matrix.mulVec_add]

omit hg hC hρ hirr hS in
/-- An element of `J(Z)` is a sum of insertions at the three arguments. -/
theorem jSpan_split {j : Fin g.1.D → ZMod g.1.field.p} (hj : j ∈ jSpan C g) :
    ∃ J : ℕ → Fin g.1.D → ZMod g.1.field.p, (∀ k < 3, J k ∈ jZ C g k) ∧ j = J 0 + J 1 + J 2 := by
  have e : jSpan C g = jZ C g 0 ⊔ jZ C g 1 ⊔ jZ C g 2 := by
    show spanVecs _ _ (jBasis C g.1) = _
    rw [jBasis, spanVecs_append, spanVecs_append]
    rfl
  rw [e] at hj
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hj
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  refine ⟨fun k => if k = 0 then a else if k = 1 then b else z, fun k hk => ?_, by simp⟩
  interval_cases k <;> simpa

omit hg hC hρ hirr hS in
/-- The component at an argument with `B_k = 0` vanishes. -/
theorem jZ_zero {k : ℕ} (hk : pairB C g.1 k = false) {t : Fin g.1.D → ZMod g.1.field.p}
    (ht : t ∈ jZ C g k) : t = 0 := by
  rw [jZ, jPart_nil hk] at ht
  have : spanVecs (decFp g.1.field.p) g.1.D ([] : List FVec) = ⊥ := by
    rw [spanVecs]; simp
  rw [this] at ht
  exact (Submodule.mem_bot _).1 ht

theorem piC_add {t : Fin g.1.D → ZMod g.1.field.p} (ht : t ∈ domM ρ C)
    (J : ℕ → Fin g.1.D → ZMod g.1.field.p) (hJ : ∀ k < 3, J k ∈ jZ C g k) {i : ℕ} (hi : i < 3) :
    piC ρ C i (t + (J 0 + J 1 + J 2)) = piC ρ C i t + J i := by
  unfold piC
  by_cases hp : pairB C g.1 i = true
  · simp only [hp, ↓reduceIte]
    exact (domI_add hg hC hρ hirr hi (hS i hi hp) (ht i hi hp) J hJ).2
  · simp only [Bool.not_eq_true] at hp
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    rw [zero_add, jZ_zero (by simpa using hp) (hJ i hi)]

/-- **The domain is preserved by `J(Z)`, and `π` shifts by it.** -/
theorem domM_add {t : Fin g.1.D → ZMod g.1.field.p} (ht : t ∈ domM ρ C)
    {j : Fin g.1.D → ZMod g.1.field.p} (hj : j ∈ jSpan C g) :
    t + j ∈ domM ρ C ∧ piM ρ C (t + j) = piM ρ C t + j := by
  obtain ⟨J, hJ, rfl⟩ := jSpan_split hj
  refine ⟨fun i hi hp => (domI_add hg hC hρ hirr hi (hS i hi hp) (ht i hi hp) J hJ).1, ?_⟩
  rw [piM, piM, piC_add hg hC hρ hirr hS ht J hJ (by norm_num : 0 < 3),
    piC_add hg hC hρ hirr hS ht J hJ (by norm_num : 1 < 3),
    piC_add hg hC hρ hirr hS ht J hJ (by norm_num : 2 < 3)]
  abel

/-- **`π` takes values in `J(Z)`.** -/
theorem piM_mem {t : Fin g.1.D → ZMod g.1.field.p} (ht : t ∈ domM ρ C) :
    piM ρ C t ∈ jSpan C g := by
  have hc : ∀ i < 3, piC ρ C i t ∈ jSpan C g := by
    intro i hi
    unfold piC
    by_cases hp : pairB C g.1 i = true
    · simp only [hp, ↓reduceIte]; exact piI_mem hg hC hρ hirr hi (hS i hi hp) (ht i hi hp)
    · simp only [Bool.not_eq_true] at hp
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact Submodule.zero_mem _
  exact Submodule.add_mem _ (Submodule.add_mem _ (hc 0 (by norm_num)) (hc 1 (by norm_num)))
    (hc 2 (by norm_num))

/-- **The test of the domain decides `Ω`.** -/
theorem inOmM_iff (t : FVec) :
    inOmM C g.1 t = true ↔ decVec (decFp g.1.field.p) g.1.D t ∈ domM ρ C := by
  have key : ∀ i < 3, ((!pairB C g.1 i || inOmP C g.1 i t) = true ↔
      (pairB C g.1 i = true → decVec (decFp g.1.field.p) g.1.D t ∈ domI ρ C i)) := by
    intro i hi
    by_cases hp : pairB C g.1 i = true
    · rw [hp, Bool.not_true, Bool.false_or, inOmP_iff' hg hC hρ hirr hi (hS i hi hp)]
      exact ⟨fun h _ => h, fun h => h rfl⟩
    · simp only [Bool.not_eq_true] at hp
      simp [hp]
  rw [inOmM, Bool.and_eq_true, Bool.and_eq_true, key 0 (by norm_num), key 1 (by norm_num),
    key 2 (by norm_num)]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ i hi
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨⟨h 0 (by norm_num), h 1 (by norm_num)⟩, h 2 (by norm_num)⟩

/-- **The listed `π` decodes to `piM`.** -/
theorem decVec_piLM (t : FVec) (ht : decVec (decFp g.1.field.p) g.1.D t ∈ domM ρ C) :
    decVec (decFp g.1.field.p) g.1.D (piLM C g.1 t) =
      piM ρ C (decVec (decFp g.1.field.p) g.1.D t) := by
  have hD := D_eq hg.shape
  have hc : ∀ i < 3, ∀ z : Fin g.1.D, ((piEnt C g.1 i t z : ℕ) : ZMod g.1.field.p) =
      piC ρ C i (decVec (decFp g.1.field.p) g.1.D t) z := by
    intro i hi z
    unfold piEnt piC
    by_cases hp : pairB C g.1 i = true
    · simp only [hp, ↓reduceIte]
      rw [← decVec_piLP' hg hC hρ hirr hi (hS i hi hp) t (ht i hi hp)]
      rfl
    · simp only [Bool.not_eq_true] at hp
      simp [hp]
  funext z
  have hz : (z : ℕ) < zDim g.1 := by rw [GroupIso.W9Deep.zDim]; exact hD ▸ z.2
  simp only [decVec, piLM]
  rw [GroupIso.Deg2.Alg2.FpA.getD_map_range _ _ hz, GroupIso.Deg2.Alg2.FpA.decFp_singleton,
    cast_md, Nat.cast_add, Nat.cast_add, hc 0 (by norm_num), hc 1 (by norm_num),
    hc 2 (by norm_num)]
  rfl

end All

/-! ### The outputs -/

variable {R : TRoot} {C : ℕ} {f : CallSt}

/-- The settings of all paired pairs at the comparison of Step G7. -/
theorem setup_all (hC : lcC1 ≤ C) (hf : G7Hyp R C f) :
    ∃ (_ : Fact (tCall C f).1.field.p.Prime)
      (ρ : (i : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d i))
        (Fin ((tCall C f).1.d i)) (ZMod (tCall C f).1.field.p)),
      (tCall C f).1.RepOK (decFp (tCall C f).1.field.p) ρ ∧
      ∀ i < 3, pairB C (tCall C f).1 i = true →
        Setting (Dh C (tCall C f) ρ) (ρ (othJ i)) (ρ (othL i)) (nZ C (tCall C f) i) := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have : Fact (tCall C f).1.field.p.Prime := ⟨hg.ok.1.1⟩
  obtain ⟨ρ, hρ⟩ := hg.ok.1.2.2.rep
  exact ⟨inferInstance, ρ, hρ, fun i _ hp => GroupIso.W17Bal.setting_g hg hC hρ
    (fun k hk => hf.irr k hk) (GroupIso.W17Bal.irrOn_g hC hf hρ) hp⟩

/-- **The domain and the map**, on a call with the settings of all paired pairs: the conditions
of `W16Pair.DomOK` at `g`, the source and target tests, and the listed parameters. -/
theorem domM_gen {g : CallSt} [Fact g.1.field.p.Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hg : TInv R g) (hC : lcC1 ≤ C) (hρ : g.1.RepOK (decFp g.1.field.p) ρ)
    (hirr : ∀ k < 3, IrredArg g k)
    (hS : ∀ i < 3, pairB C g.1 i = true → Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i)) (nZ C g i))
    (hx : inOmM C g.1 g.1.x = true) :
    ∃ (Ω : Set (Fin g.1.D → ZMod g.1.field.p))
      (π : (Fin g.1.D → ZMod g.1.field.p) → Fin g.1.D → ZMod g.1.field.p),
      ((∀ ρ', g.1.RepOK (decFp g.1.field.p) ρ' → ∀ h, ∀ t ∈ Ω,
          (g.1.L ρ' h) *ᵥ t ∈ Ω ∧ π ((g.1.L ρ' h) *ᵥ t) = (g.1.L ρ' h) *ᵥ π t) ∧
        (∀ j ∈ jSpan C g, ∀ t ∈ Ω, t + j ∈ Ω ∧ π (t + j) = π t + j) ∧
        (∀ t ∈ Ω, π t ∈ jSpan C g)) ∧
      decVec (decFp g.1.field.p) g.1.D g.1.x ∈ Ω ∧
      (inOmM C g.1 g.1.y = true ↔ decVec (decFp g.1.field.p) g.1.D g.1.y ∈ Ω) ∧
      (inOmM C g.1 g.1.y = true →
        decVec (decFp g.1.field.p) g.1.D (piLM C g.1 g.1.x) =
          π (decVec (decFp g.1.field.p) g.1.D g.1.x) ∧
        decVec (decFp g.1.field.p) g.1.D (piLM C g.1 g.1.y) =
          π (decVec (decFp g.1.field.p) g.1.D g.1.y)) := by
  have hxΩ := (inOmM_iff hg hC hρ hirr hS _).1 hx
  refine ⟨domM ρ C, piM ρ C, ⟨?_, ?_, ?_⟩, hxΩ, inOmM_iff hg hC hρ hirr hS _, fun hy =>
    ⟨decVec_piLM hg hC hρ hirr hS _ hxΩ,
      decVec_piLM hg hC hρ hirr hS _ ((inOmM_iff hg hC hρ hirr hS _).1 hy)⟩⟩
  · intro ρ' hρ' h t ht
    have e : ρ' = ρ := GroupIso.Deg2.Alg.rep_unique hρ' hρ
    subst e
    exact domM_act hg hC hρ' hirr hS ht h
  · intro j hj t ht
    exact domM_add hg hC hρ hirr hS ht hj
  · intro t ht
    exact piM_mem hg hC hρ hirr hS ht

/-- **The explicitly tested domain is correct**: if the source lies in `Ω`, the output `extM`
meets `W16Pair.ExtOK` (`tensor:affine-reduction`). -/
theorem extM_ok (hC : lcC1 ≤ C) (hf : G7Hyp R C f)
    (hx : inOmM C (tCall C f).1 (tCall C f).1.x = true) :
    ExtOK R C f (extM C (tCall C f)) := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨_, ρ, hρ, hS⟩ := setup_all hC hf
  obtain ⟨Ω, π, hdom, hxΩ, hyΩ, hπ⟩ :=
    domM_gen hg hC hρ (fun k hk => hf.irr k hk) hS hx
  exact ⟨fun o ho => by simp [extM] at ho, fun _ => ⟨Ω, π, hdom, hxΩ, hyΩ, hπ⟩⟩

/-- **The target in the domain and the source outside it**: the transporter is empty. -/
theorem emptyM_ok (hC : lcC1 ≤ C) (hf : G7Hyp R C f)
    (hx : inOmM C (tCall C f).1 (tCall C f).1.x = false)
    (hy : inOmM C (tCall C f).1 (tCall C f).1.y = true) :
    ExtOK R C f emptyExt := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  obtain ⟨_, ρ, hρ, hS⟩ := setup_all hC hf
  have hirr : ∀ k < 3, IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  have hE : PostT R (tCall C f) none := by
    have hm : (tCall C f).1.m = R.m := hg.ok.2
    refine ⟨fun σ _ hσ => ?_, fun w gs h => by simp at h⟩
    obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
    obtain ⟨Rm, RL⟩ := R
    dsimp only at hm
    subst hm
    obtain ⟨h, -, he⟩ := (GroupIso.W15Alt.mem_tr_iff hg hρ hch σ).1 hσ
    have hyΩ := (inOmM_iff hg hC hρ hirr hS _).1 hy
    rw [← he] at hyΩ
    have hcJ : ch h ∈ jSpan C (tCall C f) := hf.input.2 ρ hρ ch hch h
    have h1 := (domM_add hg hC hρ hirr hS hyΩ (Submodule.neg_mem _ hcJ)).1
    rw [add_neg_cancel_right] at h1
    have h2 := (domM_act hg hC hρ hirr hS h1 h⁻¹).1
    rw [Matrix.mulVec_mulVec, ← GroupIso.Deg2.Alg.L_mul (tCall C f).1 ρ rfl, inv_mul_cancel,
      GroupIso.Deg2.Alg.L_one (tCall C f).1 ρ rfl, Matrix.one_mulVec] at h2
    have := (inOmM_iff hg hC hρ hirr hS _).2 h2
    rw [hx] at this
    exact Bool.false_ne_true this
  refine ⟨fun o ho => ?_, fun h => by simp [emptyExt] at h⟩
  simp only [emptyExt, Option.some.injEq] at ho
  subst ho
  refine ⟨⟨fun g' h' => by simp [emptyOut] at h', fun _ => ⟨fun a' ha => ?_,
    fun h' => by simp [emptyOut] at h', fun h' => by simp [emptyOut] at h'⟩⟩,
    fun _ pl hpl => by simp [emptyOut, locOf] at hpl⟩
  simp only [emptyOut, Option.some.injEq] at ha
  exact ha ▸ hE

end GroupIso.W18Paired
