import GroupIso.Classical.Alg.Cogen.W5.UnivRows

/-!
# The odd-characteristic cogenerator: the numerator of the universal model

Helpers for `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`), namespace
`GroupIso.Classical.W5Cogen`. The numerator of `I` is spanned by the solutions of `Θ A = A Θ` of
every component, placed at its coordinates (`numVecsL`); a vector lies in it iff every block lies
in the numerator `univN j` of its component (`univ_hNI1`, `univ_hNI2`): everything on a component
of `M`, the commutant of `θ_i` on a chain component.
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.MatrixGroup.Alg GroupIso.W4Cogen

/-! ### Membership in spans of decoded vectors -/

theorem addSubgroup_smul_mem {p n : ℕ} [NeZero p] (H : AddSubgroup (Fin n → ZMod p)) (c : ZMod p)
    {x : Fin n → ZMod p} (hx : x ∈ H) : c • x ∈ H := by
  rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
  exact H.nsmul_mem hx _

/-- A `ZMod p`-span lies in an additive subgroup containing its generators. -/
theorem span_le_addSubgroup {p n : ℕ} [NeZero p] (S : Set (Fin n → ZMod p))
    (H : AddSubgroup (Fin n → ZMod p)) (hS : S ⊆ H) :
    (Submodule.span (ZMod p) S).toAddSubgroup ≤ H := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact H.zero_mem
  | add y z _ _ hy hz => exact H.add_mem hy hz
  | smul c y _ hy => exact addSubgroup_smul_mem H c hy

theorem span_toAddSubgroup_eq_closure {p n : ℕ} [NeZero p] (S : Set (Fin n → ZMod p)) :
    (Submodule.span (ZMod p) S).toAddSubgroup = AddSubgroup.closure S :=
  le_antisymm (span_le_addSubgroup S _ AddSubgroup.subset_closure)
    ((AddSubgroup.closure_le _).2 Submodule.subset_span)

/-! ### The numerators of the components -/

section Num

variable (I : ReprRedInst) [Fact I.p.Prime]

omit [Fact I.p.Prime] in
theorem extShape_getD (_hI : I.Valid) {j : ℕ} (hj : j < (extZ I).length) :
    (extShape I.t (shapeT I.shape)).getD j [] = (extZ I)[j].map toT := by
  rw [extShape_eq, List.getD_eq_getElem _ _ (by simpa [shapeT] using hj)]
  simp [shapeT]

omit [Fact I.p.Prime] in
theorem cAL_ext (hI : I.Valid) {j : ℕ} (hj : j < (extZ I).length) :
    cAL I.dims ((extShape I.t (shapeT I.shape)).getD j []) = cA I (extZ I)[j] := by
  rw [extShape_getD I hI hj, cAL_toT]

omit [Fact I.p.Prime] in
theorem cBL_ext (hI : I.Valid) {j : ℕ} (hj : j < (extZ I).length) :
    cBL I.dims ((extShape I.t (shapeT I.shape)).getD j []) = cB I (extZ I)[j] := by
  rw [extShape_getD I hI hj, cBL_toT]

omit [Fact I.p.Prime] in
theorem compDim_ext (hI : I.Valid) {j : ℕ} (hj : j < (extZ I).length) :
    compDim I.d (extZ I)[j] = cA I (extZ I)[j] * cB I (extZ I)[j] :=
  compDim_eq I _ (length_le_two_extZ I hI (List.getElem_mem hj))

/-- The numerator of the component `j`. -/
def univN (j : ℕ) (hj : j < (extZ I).length) : AddSubgroup (Fin (compDim I.d (extZ I)[j]) → ZMod I.p) :=
  if j < I.shape.length then ⊤ else numChain I ((j - I.shape.length) % I.t) _

omit [Fact I.p.Prime] in
theorem pairsL_getD_shape {j : ℕ} (hj : j < I.shape.length) :
    (pairsL I.p I.dims I.gens (shapeT I.shape) I.budget).getD j [] = [] := by
  rw [pairsL, List.getD_append _ _ _ _ (by simpa [shapeT] using hj),
    List.getD_eq_getElem _ _ (by simpa [shapeT] using hj)]
  simp

omit [Fact I.p.Prime] in
theorem pairsL_getD_chain {m : ℕ} (hm : m < 2 * I.t) :
    (pairsL I.p I.dims I.gens (shapeT I.shape) I.budget).getD (I.shape.length + m) [] =
      [(iθ I (m % I.t), iθ I (m % I.t))] := by
  have hshT : (shapeT I.shape).length = I.shape.length := by simp [shapeT]
  rw [← hshT, pairsL, List.getD_append_right _ _ _ _ (by simp),
    List.getD_eq_getElem _ _ (by simpa using hm)]
  simp [thetaL, iθ]

/-- **Membership in the numerator of a component** through the solutions of `Θ A = A Θ`. -/
theorem mem_univN_iff (_hI : I.Valid) {j : ℕ} (hj : j < (extZ I).length)
    (u : Fin (compDim I.d (extZ I)[j]) → ZMod I.p) :
    u ∈ univN I j hj ↔ (fun k : Fin (cA I (extZ I)[j] * cB I (extZ I)[j]) => vget u k) ∈
      spanVecs (decFp I.p) (cA I (extZ I)[j] * cB I (extZ I)[j])
        (interBasis I.p (cA I (extZ I)[j]) (cB I (extZ I)[j])
          ((pairsL I.p I.dims I.gens (shapeT I.shape) I.budget).getD j [])) := by
  rw [mem_interBasis_span]
  have hunv : ∀ (a : Fin (cA I (extZ I)[j])) (b : Fin (cB I (extZ I)[j])),
      unvecR (fun k : Fin (cA I (extZ I)[j] * cB I (extZ I)[j]) => vget u k) a b =
        vget u ((a : ℕ) * cB I (extZ I)[j] + b) := by
    intro a b
    simp only [unvecR, finProdFinEquiv_apply_val]
    congr 1; ring
  by_cases hs : j < I.shape.length
  · rw [pairsL_getD_shape I hs]
    simp [univN, hs]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs)
    have hm : m < 2 * I.t := by rw [length_extZ] at hj; omega
    rw [pairsL_getD_chain I hm]
    have hc := extZ_getElem_chain I hm
    have hcA : cA I (extZ I)[I.shape.length + m] = I.d (m % I.t) := by rw [hc]; rfl
    have hcB : cB I (extZ I)[I.shape.length + m] = I.d (m % I.t) := by rw [hc]; rfl
    simp only [univN, hs, ite_false, List.mem_singleton, forall_eq]
    constructor
    · intro h
      have h' : decMat (decFp I.p) (I.d (m % I.t)) (I.d (m % I.t)) (iθ I (m % I.t)) *
          unvecM I (I.d (m % I.t)) u = unvecM I (I.d (m % I.t)) u *
          decMat (decFp I.p) (I.d (m % I.t)) (I.d (m % I.t)) (iθ I (m % I.t)) := by
        rw [Nat.add_sub_cancel_left] at h
        exact h
      revert h'
      generalize cA I (extZ I)[I.shape.length + m] = A at hcA hunv ⊢
      generalize cB I (extZ I)[I.shape.length + m] = B at hcB hunv ⊢
      subst hcA hcB
      intro h'
      convert h' using 2 <;> (ext a b; rw [hunv]; rfl)
    · intro h
      show decMat (decFp I.p) (I.d ((I.shape.length + m - I.shape.length) % I.t))
          (I.d ((I.shape.length + m - I.shape.length) % I.t))
          (iθ I ((I.shape.length + m - I.shape.length) % I.t)) * unvecM I _ u =
        unvecM I _ u * decMat (decFp I.p) _ _ (iθ I ((I.shape.length + m - I.shape.length) % I.t))
      rw [Nat.add_sub_cancel_left]
      revert h
      generalize cA I (extZ I)[I.shape.length + m] = A at hcA hunv ⊢
      generalize cB I (extZ I)[I.shape.length + m] = B at hcB hunv ⊢
      subst hcA hcB
      intro h
      convert h using 2 <;> (ext a b; rw [hunv]; rfl)

omit [Fact I.p.Prime] in
theorem placeL_decVec {j : ℕ} (hj : j < (extZ I).length) (w : FVec)
    (hw : w.length ≤ compDim I.d (extZ I)[j]) :
    decVec (decFp I.p) (shapeDim I.d (extZ I)) (placeL (compOff I.d (extZ I) j) w) =
      placeV (extZ I) j hj (fun c => decFp I.p (w.getD c [])) := by
  funext k
  rw [decVec_placeL]
  simp only [placeV]
  split_ifs with h
  · by_cases hk : (k : ℕ) - compOff I.d (extZ I) j < compDim I.d (extZ I)[j]
    · rw [vget_of_lt _ hk]
    · rw [vget_of_le _ (Nat.le_of_not_lt hk), decFp_getD_of_length_le (by omega)]
  · rfl

/-- The numerator of `I`. -/
abbrev univNI : AddSubgroup (Fin (shapeDim I.d (extZ I)) → ZMod I.p) :=
  (spanVecs (decFp I.p) (shapeDim I.d (extZ I))
    (numVecsL I.p I.dims I.gens (shapeT I.shape) I.budget)).toAddSubgroup

theorem length_interBasis {m n : ℕ} {pairs : List (FMat × FMat)} {w : FVec}
    (hw : w ∈ interBasis I.p m n pairs) : w.length = m * n :=
  (FpLA.kernel_wellFormed _ _ _ w hw).1

omit [Fact I.p.Prime] in
theorem mem_numVecsL (hI : I.Valid) {v : FVec}
    (hv : v ∈ numVecsL I.p I.dims I.gens (shapeT I.shape) I.budget) :
    ∃ (j : ℕ) (hj : j < (extZ I).length) (w : FVec),
      w ∈ interBasis I.p (cA I (extZ I)[j]) (cB I (extZ I)[j])
        ((pairsL I.p I.dims I.gens (shapeT I.shape) I.budget).getD j []) ∧
      v = placeL (compOff I.d (extZ I) j) w := by
  simp only [numVecsL, List.mem_flatMap, List.mem_range, List.mem_map] at hv
  obtain ⟨j, hj, w, hw, rfl⟩ := hv
  have hj' : j < (extZ I).length := by
    rw [extShape_eq, shapeT, List.length_map] at hj; exact hj
  refine ⟨j, hj', w, ?_, ?_⟩
  · rwa [cAL_ext I hI hj', cBL_ext I hI hj'] at hw
  · rw [extShape_eq, colOffL_eq I hI]

/-- **Blocks of the numerator lie in the numerators of the components.** -/
theorem univ_hNI1 (hI : I.Valid) {x : Fin (shapeDim I.d (extZ I)) → ZMod I.p}
    (hx : x ∈ univNI I) (j : ℕ) (hj : j < (extZ I).length) :
    blkV (extZ I) j hj x ∈ univN I j hj := by
  have key : univNI I ≤ (univN I j hj).comap (blkHom (extZ I) j hj) := by
    refine span_le_addSubgroup _ _ ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨j', hj', w, hw, rfl⟩ := mem_numVecsL I hI hv
    have hwl := length_interBasis I hw
    rw [SetLike.mem_coe, AddSubgroup.mem_comap,
      placeL_decVec I hj' w (by rw [hwl, compDim_ext I hI hj'])]
    change blkV _ _ _ _ ∈ _
    by_cases hjj : j = j'
    · subst hjj
      have e : blkV (extZ I) j hj (placeV (extZ I) j hj'
          fun (c : Fin (compDim I.d (extZ I)[j])) => decFp I.p (w.getD c [])) =
          fun (c : Fin (compDim I.d (extZ I)[j])) => decFp I.p (w.getD c []) := by
        funext r; rw [blkV_placeV _ hj' hj, ite_eq_left rfl, vget_of_lt _ r.2]
      rw [e, mem_univN_iff I hI]
      refine Submodule.subset_span ⟨w, hw, funext fun k => ?_⟩
      rw [vget_of_lt _ (by rw [compDim_ext I hI hj]; exact k.2)]
      rfl
    · have e : blkV (extZ I) j hj (placeV (extZ I) j' hj'
          fun (c : Fin (compDim I.d (extZ I)[j'])) => decFp I.p (w.getD c [])) = 0 := by
        funext r; rw [blkV_placeV _ hj' hj, ite_eq_right hjj]; rfl
      rw [e]; exact zero_mem _
  exact key hx

/-- **Vectors of a component numerator lie in the numerator.** -/
theorem univ_hNI2 (hI : I.Valid) (j : ℕ) (hj : j < (extZ I).length)
    (u : Fin (compDim I.d (extZ I)[j]) → ZMod I.p) (hu : u ∈ univN I j hj) :
    placeV (extZ I) j hj u ∈ univNI I := by
  rw [mem_univN_iff I hI] at hu
  have hcd := compDim_ext I hI hj
  let Φ : (Fin (cA I (extZ I)[j] * cB I (extZ I)[j]) → ZMod I.p) →ₗ[ZMod I.p]
      (Fin (shapeDim I.d (extZ I)) → ZMod I.p) :=
    { toFun := fun y => placeV (extZ I) j hj (fun c => vget y c)
      map_add' := fun y z => by
        rw [← placeV_add]; congr 1; funext c; exact vget_add y z c
      map_smul' := fun c y => by
        rw [RingHom.id_apply, ← placeV_smul]; congr 1; funext c'; exact vget_smul c y c' }
  have hmap : Submodule.map Φ (spanVecs (decFp I.p) (cA I (extZ I)[j] * cB I (extZ I)[j])
      (interBasis I.p (cA I (extZ I)[j]) (cB I (extZ I)[j])
        ((pairsL I.p I.dims I.gens (shapeT I.shape) I.budget).getD j []))) ≤
      spanVecs (decFp I.p) (shapeDim I.d (extZ I))
        (numVecsL I.p I.dims I.gens (shapeT I.shape) I.budget) := by
    rw [spanVecs, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨placeL (compOff I.d (extZ I) j) w, ?_, ?_⟩
    · simp only [numVecsL, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨j, by rw [extShape_eq, shapeT, List.length_map]; exact hj, w, ?_, ?_⟩
      · rwa [cAL_ext I hI hj, cBL_ext I hI hj]
      · rw [extShape_eq, colOffL_eq I hI]
    · have hwl := length_interBasis I hw
      rw [placeL_decVec I hj w (by rw [hwl, hcd])]
      change _ = placeV _ _ _ _
      congr 1
      funext c
      rw [vget_of_lt _ (by rw [← hcd]; exact c.2)]
      rfl
  have := hmap (Submodule.mem_map_of_mem hu)
  have e : Φ (fun k => vget u k) = placeV (extZ I) j hj u := by
    change placeV _ _ _ _ = _
    congr 1
    funext c
    rw [vget_of_lt _ (by rw [← hcd]; exact c.2), vget_of_lt _ c.2]
  rw [e] at this
  exact this

end Num

end GroupIso.Classical.W5Cogen
