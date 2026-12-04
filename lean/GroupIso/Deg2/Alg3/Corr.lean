import GroupIso.Deg2.Alg3.Proj

/-!
# Restricting a quotient to an invariant subspace

`transport:r3-selected-summands-exact-fibers` (`transport:reset`): the remaining affine fibre after the quotient call on
`pr_A(N)/pr_A(P)` has direction space `(N ∩ ker pr_A + P)/P ≅ (N ∩ ker pr_A)/(P ∩ ker pr_A)`, and
the points and translations are moved into `ker pr_A` by representatives modulo `P`. This file
proves the part that does not depend on coordinates: for an invariant subspace `W` with
`N ≤ W + P`, the instance with `N' = N ∩ W`, `P' = P ∩ W` and data moved into `W` modulo `P`
(`CorrHyp`) is valid (`withData_valid`), and has the same transporter (`withData_trans`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

/-- The instance with new spanning lists of `P`, `N` and new data `c`, `x`, `y`. -/
def withData (I : QTMTInst) (P N c : List FVec) (x y : FVec) : QTMTInst :=
  { I with
    P := P
    N := N
    c := c
    x := x
    y := y }

section Corr

variable {p : ℕ} [Fact p.Prime] {I : QTMTInst} {P' N' c' : List FVec} {x' y' : FVec}

/-- **The hypotheses of a restriction** to an invariant subspace `W` with `N ≤ W + P`. -/
structure CorrHyp (I : QTMTInst) (p : ℕ) (W : Submodule (ZMod p) (Fin I.D → ZMod p))
    (P' N' c' : List FVec) (x' y' : FVec) : Prop where
  inv : ∀ ρ, I.RepOK (decFp p) ρ → ∀ h, W.map (Matrix.toLin' (I.L ρ h)) ≤ W
  N_eq : spanVecs (decFp p) I.D N' = I.Nsp (decFp p) ⊓ W
  P_eq : spanVecs (decFp p) I.D P' = I.Psp (decFp p) ⊓ W
  cov : I.Nsp (decFp p) ≤ W ⊔ I.Psp (decFp p)
  x_mem : decVec (decFp p) I.D x' ∈ W ∧
    decVec (decFp p) I.D x' - decVec (decFp p) I.D I.x ∈ I.Psp (decFp p)
  y_mem : decVec (decFp p) I.D y' ∈ W ∧
    decVec (decFp p) I.D y' - decVec (decFp p) I.D I.y ∈ I.Psp (decFp p)
  c_mem : ∀ j < I.gens.length, decVec (decFp p) I.D (c'.getD j []) ∈ W ∧
    decVec (decFp p) I.D (c'.getD j []) - decVec (decFp p) I.D (I.c.getD j []) ∈ I.Psp (decFp p)
  wf : ∀ v ∈ P' ++ N' ++ c' ++ [x', y'], WellFormedVec p 1 I.D v

variable {k : ℕ} {W : Submodule (ZMod p) (Fin I.D → ZMod p)}
  (hv : I.ValidOver (decFp p) k) (hC : CorrHyp I p W P' N' c' x' y')
include hv hC

/-- The moved translation: `ĉ_h` minus a representative in `P`, inside `W`. -/
theorem exists_moved {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch) (h : I.H) :
    ∃ v, v ∈ W ∧ v ∈ I.Nsp (decFp p) ∧ v - ch h ∈ I.Psp (decFp p) := by
  obtain ⟨w, hw, q, hq, hwq⟩ := Submodule.mem_sup.1 (hC.cov (hch.1 h))
  refine ⟨w, hw, ?_, ?_⟩
  · have : w = ch h - q := by rw [← hwq]; abel
    rw [this]; exact Submodule.sub_mem _ (hch.1 h) (hv.P_le_N hq)
  · have : w - ch h = -q := by rw [← hwq]; abel
    rw [this]; exact Submodule.neg_mem _ hq

/-- The moved translations. -/
noncomputable def movedCh {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch) : I.H → Fin I.D → ZMod p :=
  fun h => (exists_moved hv hC hch h).choose

theorem movedCh_spec {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch) (h : I.H) :
    movedCh hv hC hch h ∈ W ∧ movedCh hv hC hch h ∈ I.Nsp (decFp p) ∧
      movedCh hv hC hch h - ch h ∈ I.Psp (decFp p) :=
  (exists_moved hv hC hch h).choose_spec


/-- The moved translations form a cocycle of the restricted instance. -/
theorem movedCh_ok {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (hρ : I.RepOK (decFp p) ρ) {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch) :
    (withData I P' N' c' x' y').CocycleOK (decFp p) ρ (movedCh (I := I) hv hC hch) := by
  have hN : (withData I P' N' c' x' y').Nsp (decFp p) = I.Nsp (decFp p) ⊓ W := hC.N_eq
  have hP : (withData I P' N' c' x' y').Psp (decFp p) = I.Psp (decFp p) ⊓ W := hC.P_eq
  have hspec := movedCh_spec hv hC hch
  set m := movedCh hv hC hch
  have hPinv : ∀ g, ∀ v ∈ I.Psp (decFp p), (I.L ρ g).mulVec v ∈ I.Psp (decFp p) := fun g v hv' =>
    (hv.invariant ρ hρ g).2 ⟨v, hv', rfl⟩
  have hWinv : ∀ g, ∀ v ∈ W, (I.L ρ g).mulVec v ∈ W := fun g v hv' =>
    hC.inv ρ hρ g ⟨v, hv', rfl⟩
  refine ⟨fun h => ?_, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · rw [hN]; exact ⟨(hspec h).2.1, (hspec h).1⟩
  · rw [hP]
    show m (g * h) - (m g + (I.L ρ g).mulVec (m h)) ∈ I.Psp (decFp p) ⊓ W
    refine ⟨?_, ?_⟩
    · have e : m (g * h) - (m g + (I.L ρ g).mulVec (m h)) =
          (ch (g * h) - (ch g + (I.L ρ g).mulVec (ch h))) + (m (g * h) - ch (g * h)) -
            (m g - ch g) - (I.L ρ g).mulVec (m h - ch h) := by
        rw [Matrix.mulVec_sub]; abel
      rw [e]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (hch.2.1 g h)
        (hspec _).2.2) (hspec _).2.2) (hPinv g _ (hspec h).2.2)
    · exact Submodule.sub_mem _ (hspec _).1 (Submodule.add_mem _ (hspec g).1 (hWinv g _ (hspec h).1))
  · rw [hP]
    have hcj := hC.c_mem j hj
    set hh : I.H := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩
    show m hh - decVec (decFp p) I.D (c'.getD j []) ∈ I.Psp (decFp p) ⊓ W
    refine ⟨?_, Submodule.sub_mem _ (hspec _).1 hcj.1⟩
    have e : m hh - decVec (decFp p) I.D (c'.getD j []) = (m hh - ch hh) +
        (ch hh - decVec (decFp p) I.D (I.c.getD j [])) -
        (decVec (decFp p) I.D (c'.getD j []) - decVec (decFp p) I.D (I.c.getD j [])) := by abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (hspec _).2.2 (hch.2.2 j hj σ hσ)) hcj.2

/-- **The restricted instance is valid.** -/
theorem withData_valid (hfield : I.field = FieldPres.prime p) :
    (withData I P' N' c' x' y').ValidOver (decFp p) k := by
  have hN : (withData I P' N' c' x' y').Nsp (decFp p) = I.Nsp (decFp p) ⊓ W := hC.N_eq
  have hP : (withData I P' N' c' x' y').Psp (decFp p) = I.Psp (decFp p) ⊓ W := hC.P_eq
  refine ⟨hv.perms, hv.reps_len, hv.reps_wf, hv.rep, hv.factors, hv.degree, ?_, ?_,
    fun ρ hρ h => ?_, fun ρ hρ => ?_, ?_, ?_, hv.budget⟩
  · intro v hv'
    rw [show (withData I P' N' c' x' y').field = FieldPres.prime p from hfield]
    exact hC.wf v hv'
  · rw [hN, hP]; exact inf_le_inf_right _ hv.P_le_N
  · rw [hN, hP]
    exact ⟨(Submodule.map_inf_le _).trans (inf_le_inf (hv.invariant ρ hρ h).1 (hC.inv ρ hρ h)),
      (Submodule.map_inf_le _).trans (inf_le_inf (hv.invariant ρ hρ h).2 (hC.inv ρ hρ h))⟩
  · obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    exact ⟨_, movedCh_ok hv hC hρ hch⟩
  · rw [hN]
    refine ⟨?_, hC.x_mem.1⟩
    have e : decVec (decFp p) I.D x' = decVec (decFp p) I.D I.x +
        (decVec (decFp p) I.D x' - decVec (decFp p) I.D I.x) := by abel
    show decVec (decFp p) I.D x' ∈ _
    rw [e]; exact Submodule.add_mem _ hv.x_mem (hv.P_le_N hC.x_mem.2)
  · rw [hN]
    refine ⟨?_, hC.y_mem.1⟩
    have e : decVec (decFp p) I.D y' = decVec (decFp p) I.D I.y +
        (decVec (decFp p) I.D y' - decVec (decFp p) I.D I.y) := by abel
    show decVec (decFp p) I.D y' ∈ _
    rw [e]; exact Submodule.add_mem _ hv.y_mem (hv.P_le_N hC.y_mem.2)

/-- **The restricted instance has the same transporter.** -/
theorem withData_trans {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (hρ : I.RepOK (decFp p) ρ) {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch) :
    (withData I P' N' c' x' y').Trans (decFp p) ρ (movedCh (I := I) hv hC hch) =
      I.Trans (decFp p) ρ ch := by
  have hP : (withData I P' N' c' x' y').Psp (decFp p) = I.Psp (decFp p) ⊓ W := hC.P_eq
  have hspec := movedCh_spec hv hC hch
  have hPinv : ∀ g, ∀ v ∈ I.Psp (decFp p), (I.L ρ g).mulVec v ∈ I.Psp (decFp p) := fun g v hv' =>
    (hv.invariant ρ hρ g).2 ⟨v, hv', rfl⟩
  have hWinv : ∀ g, ∀ v ∈ W, (I.L ρ g).mulVec v ∈ W := fun g v hv' =>
    hC.inv ρ hρ g ⟨v, hv', rfl⟩
  ext σ
  simp only [QTMTInst.Trans, Set.mem_ofPred_eq]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  show _ ∈ (withData I P' N' c' x' y').Psp (decFp p) ↔ _
  rw [hP]
  show (I.L ρ h).mulVec (decVec (decFp p) I.D x') + movedCh hv hC hch h -
      decVec (decFp p) I.D y' ∈ I.Psp (decFp p) ⊓ W ↔
    (I.L ρ h).mulVec (decVec (decFp p) I.D I.x) + ch h - decVec (decFp p) I.D I.y ∈ I.Psp (decFp p)
  set X := decVec (decFp p) I.D I.x
  set Y := decVec (decFp p) I.D I.y
  set X' := decVec (decFp p) I.D x'
  set Y' := decVec (decFp p) I.D y'
  have hdiff : ((I.L ρ h).mulVec X' + movedCh hv hC hch h - Y') -
      ((I.L ρ h).mulVec X + ch h - Y) ∈ I.Psp (decFp p) := by
    have e : ((I.L ρ h).mulVec X' + movedCh hv hC hch h - Y') -
        ((I.L ρ h).mulVec X + ch h - Y) = (I.L ρ h).mulVec (X' - X) +
          (movedCh hv hC hch h - ch h) - (Y' - Y) := by
      rw [Matrix.mulVec_sub]; abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (hPinv h _ hC.x_mem.2) (hspec h).2.2)
      hC.y_mem.2
  have hW : (I.L ρ h).mulVec X' + movedCh hv hC hch h - Y' ∈ W :=
    Submodule.sub_mem _ (Submodule.add_mem _ (hWinv h _ hC.x_mem.1) (hspec h).1) hC.y_mem.1
  constructor
  · rintro ⟨h1, -⟩
    have e : (I.L ρ h).mulVec X + ch h - Y = ((I.L ρ h).mulVec X' + movedCh hv hC hch h - Y') -
        (((I.L ρ h).mulVec X' + movedCh hv hC hch h - Y') - ((I.L ρ h).mulVec X + ch h - Y)) := by
      abel
    rw [e]; exact Submodule.sub_mem _ h1 hdiff
  · intro h1
    refine ⟨?_, hW⟩
    have e : (I.L ρ h).mulVec X' + movedCh hv hC hch h - Y' =
        ((I.L ρ h).mulVec X + ch h - Y) + (((I.L ρ h).mulVec X' + movedCh hv hC hch h - Y') -
          ((I.L ρ h).mulVec X + ch h - Y)) := by abel
    rw [e]; exact Submodule.add_mem _ h1 hdiff

end Corr

end GroupIso.Deg2.Alg3
