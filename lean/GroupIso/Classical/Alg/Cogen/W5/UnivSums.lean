import GroupIso.Classical.Alg.Cogen.W5.UnivDen

/-!
# The odd-characteristic cogenerator: the summands of the universal model by index

Helpers for `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`), namespace
`GroupIso.Classical.W5Cogen`: the summand `j` of the universal model is the summand of a component
of `M` (`j < |shape|`) or of a chain component; `univ_basic` and `univ_facts` collect `SumBasic` and
`SumFacts` (`shapeSum_facts`, `chainFacts_aux`), and `univ_hρ` is the block structure of the action.
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.MatrixGroup.Alg GroupIso.W4Cogen GroupIso.MatrixGroup

variable (I : ReprRedInst) [Fact I.p.Prime]

omit [Fact I.p.Prime] in
theorem univ_idx (j : Fin (univM I).s) :
    (j : ℕ) < I.shape.length ∨ ∃ m < 2 * I.t, (j : ℕ) = I.shape.length + m := by
  have := j.2
  have h2 : (univM I).s = I.shape.length + 2 * I.t := by rw [univM_s, length_extZ]
  by_cases h : (j : ℕ) < I.shape.length
  · exact Or.inl h
  · exact Or.inr ⟨j - I.shape.length, by omega, by omega⟩

omit [Fact I.p.Prime] in
theorem univS_shape (j : Fin (univM I).s) (h : (j : ℕ) < I.shape.length) :
    (univM I).S j = shapeSumL I.p I.dims (I.shape[(j : ℕ)].map toT) := by
  change (sumsL I.p I.dims (shapeT I.shape) (fieldData I))[(j : ℕ)] = _
  simp only [sumsL]
  rw [List.getElem_append_left (by simpa [shapeT] using h), List.getElem_map]
  simp [shapeT]

omit [Fact I.p.Prime] in
theorem univS_chain (j : Fin (univM I).s) {m : ℕ} (_hm : m < 2 * I.t)
    (hj : (j : ℕ) = I.shape.length + m) :
    (univM I).S j = chainSumL I.p (fieldData I) (m % I.t) := by
  change (sumsL I.p I.dims (shapeT I.shape) (fieldData I))[(j : ℕ)] = _
  simp only [sumsL, hj]
  rw [List.getElem_append_right (by simp [shapeT])]
  simp [shapeT]

omit [Fact I.p.Prime] in
theorem univTb_shape (j : Fin (univM I).s) (h : (j : ℕ) < I.shape.length) :
    univTb I j = shapeTL I.dims (I.shape[(j : ℕ)].map toT) := by
  rw [univTb, tblksL_getD_shape _ _ _ _ (by simpa [shapeT] using h)]
  simp [shapeT]

omit [Fact I.p.Prime] in
theorem univTb_chain (j : Fin (univM I).s) {m : ℕ} (hm : m < 2 * I.t)
    (hj : (j : ℕ) = I.shape.length + m) :
    univTb I j = chainTL I.p I.dims (fieldData I) (m % I.t) := by
  have hl : (shapeT I.shape).length = I.shape.length := by simp [shapeT]
  rw [univTb, hj, ← hl, tblksL_getD_chain _ _ _ _ hm]

omit [Fact I.p.Prime] in
theorem extZ_idx (j : Fin (univM I).s) : (j : ℕ) < (extZ I).length := (univM_s I) ▸ j.2

/-- The component `j`. -/
abbrev univComp (j : Fin (univM I).s) : Component := (extZ I)[(j : ℕ)]'(extZ_idx I j)

/-- The action of `g` on the component `j`. -/
noncomputable def univC (j : Fin (univM I).s) (g : I.grp) :
    Matrix (Fin (compDim I.d (univComp I j))) (Fin (compDim I.d (univComp I j))) (ZMod I.p) :=
  compMat I.p I.d (fun i => ((I.natGL i g : GL _ _) : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)))
    (univComp I j)

theorem univ_hρ (g : I.grp) (v : Fin (shapeDim I.d (extZ I)) → ZMod I.p) (j : Fin (univM I).s) :
    blkV (extZ I) j (extZ_idx I j) (((rhoN I _ rfl g : GL _ _) :
      Matrix (Fin (shapeDim I.d (extZ I))) (Fin (shapeDim I.d (extZ I))) (ZMod I.p)) *ᵥ v) =
      univC I j g *ᵥ blkV (extZ I) j (extZ_idx I j) v := by
  rw [rhoN_val, rhoExt_apply, blkV_shapeMat]
  rfl

theorem univ_basic (hI : I.Valid) (j : Fin (univM I).s) : SumBasic I ((univM I).S j) := by
  rcases univ_idx I j with h | ⟨m, hm, hj⟩
  · rw [univS_shape I j h]
    exact shapeSum_basic I hI (List.getElem_mem _)
  · rw [univS_chain I j hm hj]
    exact chainSum_basic I hI (Nat.mod_lt _ (by omega))

/-- The numerator of the component `j`. -/
abbrev univNj (j : Fin (univM I).s) := univN I j (extZ_idx I j)

theorem univ_facts (hI : I.Valid) [∀ j, Fact ((univM I).S j).field.p.Prime]
    [∀ j, Fact (Irreducible ((univM I).S j).field.toPoly)] (j : Fin (univM I).s) :
    SumFacts I ((univM I).S j) _ (univTb I j) (univNj I j) (univC I j) := by
  rcases univ_idx I j with h | ⟨m, hm, hj⟩
  · have hN : univNj I j = ⊤ := by simp [univNj, univN, h]
    rw [hN]
    have hc : (extZ I)[(j : ℕ)]'(extZ_idx I j) = I.shape[(j : ℕ)] := extZ_getElem_shape I h
    refine shapeSum_facts I hI (List.getElem_mem h) _ (univS_shape I j h) _
      (by rw [hc]) _ (univTb_shape I j h) _ ?_
    have key : ∀ c', c' = I.shape[(j : ℕ)] → ∀ g (w : Fin (compDim I.d c') → ZMod I.p)
        (A : Matrix (Fin (cA I I.shape[(j : ℕ)])) (Fin (cB I I.shape[(j : ℕ)])) (ZMod I.p)),
        (∀ (x : Fin (cA I I.shape[(j : ℕ)])) (y : Fin (cB I I.shape[(j : ℕ)])),
          vget w ((x : ℕ) * cB I I.shape[(j : ℕ)] + y) = A x y) →
        ∀ (x : Fin (cA I I.shape[(j : ℕ)])) (y : Fin (cB I I.shape[(j : ℕ)])),
          vget (compMat I.p I.d (fun i => ((I.natGL i g : GL _ _) :
            Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))) c' *ᵥ w)
            ((x : ℕ) * cB I I.shape[(j : ℕ)] + y) =
          (((compY I I.shape[(j : ℕ)] g : GL _ _) :
            Matrix (Fin (cA I I.shape[(j : ℕ)])) (Fin (cA I I.shape[(j : ℕ)])) (ZMod I.p)) * A *
            ((dualHom (cB I I.shape[(j : ℕ)]) (compX I I.shape[(j : ℕ)] g) : GL _ _) :
              Matrix (Fin (cB I I.shape[(j : ℕ)])) (Fin (cB I I.shape[(j : ℕ)])) (ZMod I.p))ᵀ) x y := by
      rintro c' rfl g w A hw x y
      exact compMat_mulVec I g _ (length_le_two I hI (List.getElem_mem h)) A w hw x y
    exact key _ hc
  · have hi : m % I.t < I.t := Nat.mod_lt _ (by omega)
    have hc := extZ_getElem_chain I hm
    have hN : univNj I j = numChain I (m % I.t) _ := by
      simp only [univNj, univN, hj, show ¬ (I.shape.length + m < I.shape.length) by omega,
        ite_false, Nat.add_sub_cancel_left]
    rw [hN, univTb_chain I j hm hj, chainTL_eq I hi]
    have hS : (univM I).S j = ⟨coordField I.p (iPoly I (m % I.t)), iN I (m % I.t),
        iN I (m % I.t), some (m % I.t, false), iE I (m % I.t), some (m % I.t, true),
        iE' I (m % I.t), 0, []⟩ := by rw [univS_chain I j hm hj, chainSumL_eq I hi]
    have key : ∀ S : SumPres, S = ⟨coordField I.p (iPoly I (m % I.t)), iN I (m % I.t),
        iN I (m % I.t), some (m % I.t, false), iE I (m % I.t), some (m % I.t, true),
        iE' I (m % I.t), 0, []⟩ → ∀ [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
        (c' : Component), c' = [⟨m % I.t, false, 0⟩, ⟨m % I.t, true, 0⟩] →
        SumFacts I S (compDim I.d c') (chainBlk I (m % I.t)) (numChain I (m % I.t) _)
          (fun g => compMat I.p I.d (fun i => ((I.natGL i g : GL _ _) :
            Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))) c') := by
      rintro S rfl _ hirr c' rfl
      have : Fact (Irreducible (coordField I.p (iPoly I (m % I.t))).toPoly) := hirr
      refine chainFacts_aux I hI hi _ (by simp [compDim]) _ fun g w A hw x y => ?_
      have := compMat_mulVec I g [⟨m % I.t, false, 0⟩, ⟨m % I.t, true, 0⟩] (by simp) A w hw x y
      refine this.trans ?_
      have hZ : ((dualHom (I.d (m % I.t)) (compX I [⟨m % I.t, false, 0⟩, ⟨m % I.t, true, 0⟩] g) :
          GL _ _) : Matrix (Fin (I.d (m % I.t))) (Fin (I.d (m % I.t))) (ZMod I.p))ᵀ =
          ((I.natGL (m % I.t) g⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) := by
        show ((dualHom (I.d (m % I.t)) (dualHom (I.d (m % I.t)) (dualHom (I.d (m % I.t))
          (I.natGL (m % I.t) g))) : GL _ _) : Matrix (Fin (I.d (m % I.t))) (Fin (I.d (m % I.t)))
            (ZMod I.p))ᵀ = _
        rw [W3Cogen.dualHom_dualHom, dualHom_val_transpose, ← map_inv]
      exact congrFun (congrFun (congrArg (fun Z => ((I.natGL (m % I.t) g : GL _ _) :
        Matrix (Fin (I.d (m % I.t))) (Fin (I.d (m % I.t))) (ZMod I.p)) * A * Z) hZ) x) y
    have hc' : univComp I j = [⟨m % I.t, false, 0⟩, ⟨m % I.t, true, 0⟩] := by
      obtain ⟨jv, hjv⟩ := j
      simp only at hj
      subst hj
      exact hc
    exact key _ hS _ hc'

end GroupIso.Classical.W5Cogen
