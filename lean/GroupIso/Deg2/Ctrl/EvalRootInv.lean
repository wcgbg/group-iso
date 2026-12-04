import GroupIso.Deg2.Ctrl.EvalRootDef
import GroupIso.Deg2.Alg3.StabBlocks
import GroupIso.MatrixGroup.LC.CoordsXi
import GroupIso.GroupIsoSec.ModuleTransport.SocleCorrect

/-!
# The basis of a catalogue module adapted to its summands

`evaluation:controlled-catalogue` (`R_t = ⊕_α R_{t,α}`) and `transport:tree-general`. For
a module `F_p^n` that is the internal direct sum of the spans `R_α` of the lists `L_α`, the
concatenation `catBasis` of bases of the `R_α` is a basis: it has `n` vectors (`catBasis_length`)
and spans (`catBasis_span`), so its matrix `B` is invertible. The coordinate block `α` of the
block dimensions `dim R_α` is mapped by `B` onto `R_α` (`blockSub_map_catB`).
-/

namespace GroupIso.Deg2.W4Eval

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.ModAlg
  Module

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The summand `α` of a catalogue module given by the spanning lists `L`. -/
abbrev Rsum (p n : ℕ) (L : List (List FVec)) (α : Fin L.length) :
    Submodule (ZMod p) (Fin n → ZMod p) :=
  spanVecs (decFp p) n (L.getD α [])

theorem length_spanBasis (l : List FVec) :
    (FpLA.spanBasis p n l).length = finrank (ZMod p) (spanVecs (decFp p) n l) := by
  rw [← FpLA.spanBasis_span, spanVecs_eq_span_range,
    finrank_span_eq_card (FpLA.spanBasis_linearIndependent n l), Fintype.card_fin]

theorem sum_map_eq_sum_fin (g : List FVec → ℕ) :
    ∀ L : List (List FVec), (L.map g).sum = ∑ α : Fin L.length, g (L.getD α [])
  | [] => by simp
  | a :: L => by
    rw [List.map_cons, List.sum_cons, sum_map_eq_sum_fin g L, List.length_cons, Fin.sum_univ_succ]
    simp

theorem sum_lengths (L : List (List FVec)) :
    ((sumBases p n L).map List.length).sum = ∑ α : Fin L.length, finrank (ZMod p) (Rsum p n L α) := by
  rw [sumBases, List.map_map]
  rw [sum_map_eq_sum_fin (fun l => (List.length ∘ FpLA.spanBasis p n) l) L]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Function.comp_apply]
  exact length_spanBasis _

variable {L : List (List FVec)}

/-- **The concatenated bases have `n` vectors.** -/
theorem catBasis_length (hI : DirectSum.IsInternal (Rsum p n L)) :
    (catBasis p n L).length = n := by
  rw [catBasis, List.length_flatten, sum_lengths]
  have e := LinearEquiv.finrank_eq (LinearEquiv.ofBijective (DirectSum.coeLinearMap (Rsum p n L)) hI)
  rw [Module.finrank_directSum, Module.finrank_fin_fun] at e
  exact e

theorem spanVecs_le_of_sub {l l' : List FVec} (h : ∀ v ∈ l, v ∈ l') :
    spanVecs (decFp p) n l ≤ spanVecs (decFp p) n l' :=
  Submodule.span_mono fun _ ⟨v, hv, he⟩ => ⟨v, h v hv, he⟩

/-- **The concatenated bases span.** -/
theorem catBasis_span (hI : DirectSum.IsInternal (Rsum p n L)) :
    spanVecs (decFp p) n (catBasis p n L) = ⊤ := by
  rw [eq_top_iff, ← hI.submodule_iSup_eq_top]
  refine iSup_le fun α => ?_
  rw [Rsum, ← FpLA.spanBasis_span]
  refine spanVecs_le_of_sub fun v hv => ?_
  rw [catBasis, List.mem_flatten]
  refine ⟨_, ?_, hv⟩
  rw [sumBases]
  exact List.mem_map_of_mem (getD_mem_of_lt α.2 [])

/-- The matrix of the concatenated bases. -/
noncomputable abbrev catB (p n : ℕ) (L : List (List FVec)) : Matrix (Fin n) (Fin n) (ZMod p) :=
  decMat (decFp p) n n (colsMatR n (catBasis p n L))

theorem catB_unit (hI : DirectSum.IsInternal (Rsum p n L)) : IsUnit (catB p n L) :=
  MatrixGroup.W3Coords.isUnit_colsMatR (catBasis_length hI) (catBasis_span hI)

theorem catB_col (k : Fin n) :
    (catB p n L).mulVec (Pi.single k 1) = decVec (decFp p) n ((catBasis p n L).getD k []) := by
  rw [Matrix.mulVec_single_one]
  funext i
  simp only [Matrix.col_apply]
  exact MatrixGroup.W3Coords.decMat_colsMatR_apply n n _ i k

/-! ### Indices in a concatenation -/

theorem flatten_getD {X : Type*} (d : X) :
    ∀ (LL : List (List X)) (α j : ℕ), α < LL.length → j < (LL.getD α []).length →
      LL.flatten.getD (((LL.map List.length).take α).sum + j) d = (LL.getD α []).getD j d
  | [], α, _, h, _ => absurd h (by simp)
  | l :: LL, 0, j, _, hj => by
    simp only [List.getD_cons_zero] at hj
    simp only [List.flatten_cons, List.map_cons, List.take_zero, List.sum_nil, zero_add,
      List.getD_cons_zero]
    rw [List.getD_append _ _ _ _ hj]
  | l :: LL, α + 1, j, h, hj => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
    simp only [List.getD_cons_succ] at hj ⊢
    simp only [List.flatten_cons, List.map_cons, List.take_succ_cons, List.sum_cons]
    rw [Nat.add_assoc, List.getD_append_right _ _ _ _ (by omega),
      show l.length + (((LL.map List.length).take α).sum + j) - l.length =
        ((LL.map List.length).take α).sum + j by omega]
    exact flatten_getD d LL α j h hj

/-- The block dimensions of a catalogue module. -/
abbrev catBs (p n : ℕ) (L : List (List FVec)) : List ℕ := (sumBases p n L).map List.length

omit [Fact p.Prime] in
theorem catBs_getD (α : Fin L.length) :
    (catBs p n L).getD α 0 = (FpLA.spanBasis p n (L.getD α [])).length := by
  rw [catBs, sumBases, List.map_map, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    ← List.getD_eq_getElem _ [] α.2]
  rfl

omit [Fact p.Prime] in
theorem catBs_length : (catBs p n L).length = L.length := by simp [catBs, sumBases]

omit [Fact p.Prime] in
theorem catBs_take_succ (α : Fin L.length) :
    ((catBs p n L).take (α + 1)).sum = ((catBs p n L).take α).sum +
      (FpLA.spanBasis p n (L.getD α [])).length := by
  have hα : (α : ℕ) < (catBs p n L).length := by rw [catBs_length]; exact α.2
  rw [List.sum_take_succ _ _ hα, ← catBs_getD, List.getD_eq_getElem _ _ hα]

omit [Fact p.Prime] in
theorem catBs_sum : (catBs p n L).sum = (catBasis p n L).length := by
  rw [catBasis, List.length_flatten]

omit [Fact p.Prime] in
/-- The vector `k` of the block `α` of the concatenated bases. -/
theorem catBasis_getD_of_inBlock {α : Fin L.length} {k : ℕ} (hk : inBlock (catBs p n L) α k) :
    (catBasis p n L).getD k [] = (FpLA.spanBasis p n (L.getD α [])).getD
      (k - ((catBs p n L).take α).sum) [] := by
  obtain ⟨h1, h2⟩ := hk
  rw [catBs_take_succ] at h2
  have e : k = ((catBs p n L).take α).sum + (k - ((catBs p n L).take α).sum) := by omega
  conv_lhs => rw [e]
  have hlen : (sumBases p n L).length = L.length := by simp [sumBases]
  have hgd : (sumBases p n L).getD α [] = FpLA.spanBasis p n (L.getD α []) := by
    rw [sumBases, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
      List.getD_eq_getElem _ _ α.2]
  have := flatten_getD ([] : FVec) (sumBases p n L) α (k - ((catBs p n L).take α).sum)
    (by rw [hlen]; exact α.2) (by rw [hgd]; omega)
  rw [hgd] at this
  exact this

/-- **The block `α` of coordinates is mapped by `B` onto the summand `R_α`.** -/
theorem blockSub_map_catB (hI : DirectSum.IsInternal (Rsum p n L)) (α : Fin L.length) :
    (blockSub p n (catBs p n L) α).map (Matrix.toLin' (catB p n L)) = Rsum p n L α := by
  classical
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : v = ∑ k : Fin n, v k • (Pi.single k 1 : Fin n → ZMod p) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv', map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : inBlock (catBs p n L) α k
    · rw [map_smul, Matrix.toLin'_apply, catB_col]
      refine Submodule.smul_mem _ _ ?_
      rw [catBasis_getD_of_inBlock hk, Rsum, ← FpLA.spanBasis_span]
      refine Submodule.subset_span ⟨_, getD_mem_of_lt ?_ [], rfl⟩
      have h1 := hk.1
      have h2 := hk.2
      rw [catBs_take_succ] at h2
      omega
    · rw [(Stab.mem_blockSub.1 hv) k hk, zero_smul, map_zero]
      exact Submodule.zero_mem _
  · rw [Rsum, ← FpLA.spanBasis_span, spanVecs, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hsum : (catBs p n L).sum = n := by rw [catBs_sum, catBasis_length hI]
    have h1 : ((catBs p n L).take (α + 1)).sum ≤ (catBs p n L).sum := by
      rw [← List.sum_take_add_sum_drop (catBs p n L) (α + 1)]; omega
    rw [catBs_take_succ] at h1
    have hlt : ((catBs p n L).take α).sum + j < n := by omega
    have hin : inBlock (catBs p n L) α (((catBs p n L).take α).sum + j) := by
      refine ⟨by omega, ?_⟩
      rw [catBs_take_succ]; omega
    refine ⟨Pi.single ⟨_, hlt⟩ 1, Stab.single_mem_blockSub hin, ?_⟩
    rw [Matrix.toLin'_apply, catB_col]
    show decVec (decFp p) n ((catBasis p n L).getD (((catBs p n L).take α).sum + j) []) = _
    rw [catBasis_getD_of_inBlock hin, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hj]

/-! ### The summands in the new coordinates -/

theorem map_catB_inv (hI : DirectSum.IsInternal (Rsum p n L)) {Bi : Matrix (Fin n) (Fin n) (ZMod p)}
    (hBi : catB p n L * Bi = 1) (β : Fin L.length) :
    (Rsum p n L β).map (Matrix.toLin' Bi) = blockSub p n (catBs p n L) β := by
  rw [← blockSub_map_catB hI β]
  exact W3Convert.blockSub_map_TiT _ _ hBi

/-- **The coordinate blocks are permuted as the summands.** -/
theorem blockSub_map_conj_catB (hI : DirectSum.IsInternal (Rsum p n L))
    {Bi : Matrix (Fin n) (Fin n) (ZMod p)} (hBi : catB p n L * Bi = 1)
    (A : Matrix (Fin n) (Fin n) (ZMod p)) (α β : Fin L.length)
    (hA : (Rsum p n L α).map (Matrix.toLin' A) = Rsum p n L β) :
    (blockSub p n (catBs p n L) α).map (Matrix.toLin' (Bi * A * catB p n L)) =
      blockSub p n (catBs p n L) β := by
  rw [W3Convert.blockSub_map_conj, blockSub_map_catB hI α, hA, map_catB_inv hI hBi β]

/-- Distinct summands of an internal direct sum of nonzero summands are distinct. -/
theorem rsum_inj (hI : DirectSum.IsInternal (Rsum p n L)) (hne : ∀ α, Rsum p n L α ≠ ⊥)
    {α β : Fin L.length} (h : Rsum p n L α = Rsum p n L β) : α = β := by
  by_contra hab
  have hd := hI.submodule_iSupIndep.pairwiseDisjoint hab
  have hd' : Disjoint (Rsum p n L α) (Rsum p n L β) := hd
  rw [h, disjoint_self] at hd'
  exact hne β hd'

/-- **The stabilizer images of the coordinate blocks** are bounded by those of the summands. -/
theorem card_blockPart_le (hI : DirectSum.IsInternal (Rsum p n L)) (hne : ∀ α, Rsum p n L α ≠ ⊥)
    {G : Type*} [Group G] (A : G →* Matrix (Fin n) (Fin n) (ZMod p))
    (σ : G →* Equiv.Perm (Fin L.length))
    (hσ : ∀ h α, (Rsum p n L α).map (Matrix.toLin' (A h)) = Rsum p n L (σ h α))
    {Bi : Matrix (Fin n) (Fin n) (ZMod p)} (hBi : catB p n L * Bi = 1) (α : Fin L.length)
    {bnd : ℕ}
    (hcard : (Set.range fun h : {h : G // σ h α = α} =>
      fun v : Rsum p n L α => (A h.1).mulVec (v : Fin n → ZMod p)).ncard ≤ bnd) :
    Nat.card {M | ∃ h : G, (blockSub p n (catBs p n L) α).map
        (Matrix.toLin' (Bi * A h * catB p n L)) = blockSub p n (catBs p n L) α ∧
      M = blockPart (catBs p n L) α (Bi * A h * catB p n L)} ≤ bnd := by
  classical
  have hBiB : Bi * catB p n L = 1 := mul_eq_one_comm.1 hBi
  set S := {M | ∃ h : G, (blockSub p n (catBs p n L) α).map
        (Matrix.toLin' (Bi * A h * catB p n L)) = blockSub p n (catBs p n L) α ∧
      M = blockPart (catBs p n L) α (Bi * A h * catB p n L)}
  set T := Set.range fun h : {h : G // σ h α = α} =>
      fun v : Rsum p n L α => (A h.1).mulVec (v : Fin n → ZMod p)
  -- the stabilizer of the block stabilizes the summand
  have hstab : ∀ h : G, (blockSub p n (catBs p n L) α).map
      (Matrix.toLin' (Bi * A h * catB p n L)) = blockSub p n (catBs p n L) α → σ h α = α := by
    intro h hh
    rw [blockSub_map_conj_catB hI hBi (A h) α (σ h α) (hσ h α)] at hh
    have h2 := congrArg (fun W => W.map (Matrix.toLin' (catB p n L))) hh
    simp only [blockSub_map_catB hI] at h2
    exact rsum_inj hI hne h2
  choose hw hwspec using fun M : S => M.2
  let F : S → T := fun M => ⟨fun v => (A (hw M)).mulVec (v : Fin n → ZMod p),
    ⟨⟨hw M, hstab _ (hwspec M).1⟩, rfl⟩⟩
  have hF : Function.Injective F := by
    intro M N hMN
    have hfun := congrArg Subtype.val hMN
    simp only [F] at hfun
    refine Subtype.ext ?_
    rw [(hwspec M).2, (hwspec N).2]
    refine W3Convert.blockPart_eq_of_eqOn fun v hv => ?_
    have hBv : (catB p n L).mulVec v ∈ Rsum p n L α := by
      rw [← blockSub_map_catB hI α]; exact ⟨v, hv, rfl⟩
    have := congrFun hfun ⟨_, hBv⟩
    simp only at this
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, this]
  have hfin : Finite T := Set.Finite.subset (Set.toFinite Set.univ) (Set.subset_univ _)
  calc Nat.card S ≤ Nat.card T := Nat.card_le_card_of_injective F hF
    _ = T.ncard := rfl
    _ ≤ bnd := hcard

end GroupIso.Deg2.W4Eval
