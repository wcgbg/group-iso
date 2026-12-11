import GroupIso.ThreeTensor.Alg4.LowAlg

/-!
# Decoding the lists of `cubic:low-presentation`

The lists computed by `lowPres` (`LowDefs.lean`) decoded over `F_p`, for parameters `s = dim W₂`,
`D = dim Z`, `r` slots, and a list `AB` of `t` matrices on `W₂ ⊕ Z` with decodings `aM k`:

* `coefL`: the coefficient map `γ ↦ (Σ_{⌊q/t⌋ = j} γ_q a_{q mod t})_j`, `F_p^{r t} → A^r`;
  `range_coefL`: its range is `A^r` for `A = span(a_k)`;
* `decVec_rmvP_iota`: the matrix `iotaRows` computes `ι ∘ coefL` (`iotaL`, `LowBlock.lean`);
  `spanVecs_map_rmvP`: spans of its images;
* `decVec_botVec`, `psiL_coefL`: the vectors `cvecs` compute `ψ ∘ coefL`;
  `mulVec_qMat_eq_zero_iff`: `kerS` spans the coefficient vectors `γ` with `ψ(coefL γ) ∈ P`;
* `mulVec_thetaM`: `Θ v = ι((x_j · v) 1)_j` for the rows `x_j` of `lamM`;
* `lamM_dot`: `u_k · x_j = δ_{kj}` for a listed basis `u` of `N₂`.
-/

namespace GroupIso.ThreeTensor.Alg4

open Turing.MultiTapeTM GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.ThreeTensor.Alg2 GroupIso.ThreeTensor.Alg3 Matrix

section Generic

variable {K : Type*} [CommRing K]

theorem mv_finset_sum {a : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Matrix (Fin a) (Fin a) K)
    (i j : ℕ) : mv (∑ q ∈ S, f q) i j = ∑ q ∈ S, mv (f q) i j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mv_zero]
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, mv_add, ih]

theorem mv_topM {s D : ℕ} (b : Matrix (Fin (s + D)) (Fin (s + D)) K) {l i : ℕ} (hl : l < s)
    (hi : i < s) : mv (topM b) l i = mv b l i := by
  rw [mv, dite_eq_left (And.intro hl hi), mv, dite_eq_left (And.intro (by omega) (by omega))]
  rfl

theorem pos_of_lt_mul {r t q : ℕ} (h : q < r * t) : 0 < t := by
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · rw [h0, mul_zero] at h; omega
  · exact h0

end Generic

section Decode

variable {p : ℕ} [Fact p.Prime] (s D r : ℕ) (AB : List FMat)

omit [Fact p.Prime] in
/-- The decoded matrix `a_k` on `W₂ ⊕ Z`. -/
noncomputable def aM (k : ℕ) : Matrix (Fin (s + D)) (Fin (s + D)) (ZMod p) :=
  decMat (decFp p) (s + D) (s + D) (AB.getD k [])

omit [Fact p.Prime] in
/-- **The coefficient map** `γ ↦ (Σ_{⌊q/t⌋ = j} γ_q a_{q mod t})_j`. -/
noncomputable def coefL :
    (Fin (r * AB.length) → ZMod p) →ₗ[ZMod p] (Fin r → Matrix (Fin (s + D)) (Fin (s + D)) (ZMod p)) where
  toFun γ j := ∑ q ∈ Finset.range (r * AB.length),
    if q / AB.length = j then vv γ q • aM s D AB (q % AB.length) else 0
  map_add' γ γ' := by
    funext j
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · simp only [vv, Pi.add_apply]; split_ifs <;> simp [add_smul]
    · rw [add_zero]
  map_smul' c γ := by
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · simp only [vv, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [mul_smul]
    · rw [smul_zero]

variable {s D r AB}

theorem coefL_apply (γ : Fin (r * AB.length) → ZMod p) (j : Fin r) :
    coefL s D r AB γ j = ∑ q ∈ Finset.range (r * AB.length),
      if q / AB.length = j then vv γ q • aM s D AB (q % AB.length) else 0 := rfl

omit [Fact p.Prime] in
theorem aM_mem_spanM {k : ℕ} (hk : k < AB.length) : aM s D AB k ∈ spanM p (s + D) AB :=
  Submodule.subset_span ⟨AB[k], List.getElem_mem hk,
    by rw [aM, List.getD_eq_getElem _ _ hk]⟩

theorem coefL_single (q : Fin (r * AB.length)) :
    coefL s D r AB (Pi.single q (1 : ZMod p)) = Pi.single ⟨q / AB.length,
      (Nat.div_lt_iff_lt_mul (pos_of_lt_mul q.2)).2 q.2⟩
      (aM s D AB (q % AB.length)) := by
  funext j
  rw [coefL_apply, Finset.sum_eq_single (q : ℕ)]
  · simp only [vv, dite_eq_left q.2, Fin.eta, Pi.single_eq_same, one_smul]
    by_cases h : (q : ℕ) / AB.length = j
    · rw [ite_eq_left h]
      obtain rfl : j = ⟨q / AB.length, (Nat.div_lt_iff_lt_mul (pos_of_lt_mul q.2)).2 q.2⟩ :=
        Fin.ext h.symm
      rw [Pi.single_eq_same]
    · rw [ite_eq_right h, Pi.single_eq_of_ne]
      intro e
      exact h (congrArg Fin.val e).symm
  · intro b _ hb
    split_ifs
    · simp only [vv]
      split_ifs with hb'
      · rw [Pi.single_eq_of_ne (fun e => hb (congrArg Fin.val e)), zero_smul]
      · rw [zero_smul]
    · rfl
  · intro h
    exact absurd (Finset.mem_range.2 q.2) h

/-- **The range of the coefficient map is `A^r`.** -/
theorem range_coefL :
    LinearMap.range (coefL s D r AB) = Submodule.pi Set.univ fun _ => spanM p (s + D) AB := by
  apply le_antisymm
  · rintro _ ⟨γ, rfl⟩ j -
    rw [coefL_apply]
    refine Submodule.sum_mem _ fun q hq => ?_
    split_ifs
    · exact Submodule.smul_mem _ _
        (aM_mem_spanM (Nat.mod_lt _ (pos_of_lt_mul (Finset.mem_range.1 hq))))
    · exact zero_mem _
  · intro β hβ
    rw [← Finset.univ_sum_single β]
    refine Submodule.sum_mem _ fun j _ => ?_
    suffices h : ∀ x ∈ spanM p (s + D) AB, Pi.single j x ∈ LinearMap.range (coefL s D r AB) from
      h _ (hβ j (Set.mem_univ _))
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hA
      have hq : (j : ℕ) * AB.length + k < r * AB.length := by
        calc (j : ℕ) * AB.length + k < (j + 1) * AB.length := by rw [Nat.succ_mul]; omega
          _ ≤ r * AB.length := Nat.mul_le_mul_right _ j.2
      refine ⟨Pi.single ⟨_, hq⟩ 1, ?_⟩
      rw [coefL_single]
      have h1 : ((j : ℕ) * AB.length + k) / AB.length = j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, zero_add]
      have h2 : ((j : ℕ) * AB.length + k) % AB.length = k := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      have e : (⟨((j : ℕ) * AB.length + k) / AB.length, by rw [h1]; exact j.2⟩ : Fin r) = j :=
        Fin.ext h1
      simp only [h2]
      rw [aM, List.getD_eq_getElem _ _ hk]
      congr 1
    | zero => rw [Pi.single_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [Pi.single_add]; exact add_mem hx hy
    | smul c x _ hx => rw [Pi.single_smul]; exact Submodule.smul_mem _ c hx

/-! ### The matrix of `ι` -/

omit [Fact p.Prime] in
theorem rmvP_iota_getD {idx : ℕ} (hidx : idx < r * s * s) (q : ℕ) :
    (((iotaRows p s r AB).getD idx []).getD q []) =
      if q < r * AB.length then [iotaE p s AB.length AB idx q] else [] := by
  simp only [iotaRows]
  rw [getD_map_range _ _ hidx]
  split_ifs with hq
  · rw [getD_map_range _ _ hq]
  · rw [List.getD_eq_default _ _ (by simpa using hq)]

/-- **`iotaRows` computes `ι ∘ coefL`.** -/
theorem decVec_rmvP_iota (N : ℕ) (γl : FVec) :
    decVec (decFp p) N (rmvP p (r * s * s) (r * AB.length) (iotaRows p s r AB) γl) =
      iotaL s D r N (coefL s D r AB (decVec (decFp p) (r * AB.length) γl)) := by
  funext idx
  rw [iotaL_apply]
  by_cases hidx : (idx : ℕ) < r * s * s
  · have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h] at hidx; simp at hidx
      · exact h
    have hj : (idx : ℕ) / s / s < r :=
      (Nat.div_lt_iff_lt_mul hs).2 ((Nat.div_lt_iff_lt_mul hs).2 hidx)
    simp only [decVec, rmvP]
    rw [getD_map_range _ _ hidx, decFp_singleton, cast_dotP]
    simp only [iotaF, slot, dite_eq_left hj, coefL_apply]
    rw [mv_topM _ (Nat.mod_lt _ hs) (Nat.mod_lt _ hs), mv_finset_sum,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [vel, rmvP_iota_getD hidx, ite_eq_left q.2, List.headD_cons]
    simp only [iotaE]
    by_cases h : (idx : ℕ) / s / s = q / AB.length
    · rw [ite_eq_left h, ite_eq_left h.symm, mv_smul, cast_md, vv, dite_eq_left q.2, mv,
        dite_eq_left (And.intro (by have := Nat.mod_lt idx hs; omega)
          (by have := Nat.mod_lt (idx / s) hs; omega))]
      simp only [aM, decMat, decVec, decFp, vel, elt]
      ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Nat.cast_zero, zero_mul, mv_zero]
  · rw [iotaF_of_le (by omega)]
    simp only [decVec, rmvP]
    rw [List.getD_eq_default _ _ (by simpa using hidx)]
    simp [decFp]

/-- **Spans of the images under `iotaRows`.** -/
theorem spanVecs_map_rmvP (N : ℕ) (L : List FVec) :
    spanVecs (decFp p) N (L.map (rmvP p (r * s * s) (r * AB.length) (iotaRows p s r AB))) =
      (spanVecs (decFp p) (r * AB.length) L).map (iotaL s D r N ∘ₗ coefL s D r AB) := by
  rw [spanVecs, spanVecs, Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨γl, hγl, rfl⟩ := List.mem_map.1 hv
    exact ⟨_, ⟨γl, hγl, rfl⟩, (decVec_rmvP_iota N γl).symm⟩
  · rintro ⟨_, ⟨γl, hγl, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map_of_mem hγl, decVec_rmvP_iota N γl⟩

theorem spanVecs_unitV (n : ℕ) :
    spanVecs (decFp p) n ((List.range n).map (unitV n)) = ⊤ := by
  refine eq_top_iff.2 fun γ _ => ?_
  rw [← Finset.univ_sum_single γ]
  refine Submodule.sum_mem _ fun q _ => ?_
  have : Pi.single q (γ q) = γ q • (Pi.single q 1 : Fin n → ZMod p) := by
    funext i; simp [Pi.single_apply]
  rw [this]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨unitV n q, ?_, ?_⟩)
  · exact List.mem_map.2 ⟨q, List.mem_range.2 q.2, rfl⟩
  · rw [decVec_unitV n q q.2]

/-- **`N' = ι(A^r)`.** -/
theorem spanVecs_nVecs (N : ℕ) :
    spanVecs (decFp p) N (nVecs p s r AB) =
      (Submodule.pi Set.univ fun _ => spanM p (s + D) AB).map (iotaL s D r N) := by
  have e : nVecs p s r AB = ((List.range (r * AB.length)).map (unitV (r * AB.length))).map
      (rmvP p (r * s * s) (r * AB.length) (iotaRows p s r AB)) := by
    rw [nVecs, List.map_map]
    rfl
  rw [e, spanVecs_map_rmvP (D := D), spanVecs_unitV, Submodule.map_comp, ← LinearMap.range_eq_map,
    range_coefL]

/-! ### The map `ψ` -/

omit [Fact p.Prime] in
/-- The listed vector `u_j`, as a function of `j : ℕ`. -/
noncomputable def uN (D : ℕ) (U : List FVec) (j : ℕ) : Fin D → ZMod p := decVec (decFp p) D (U.getD j [])

theorem decVec_botVec (a : FMat) (u : FVec) :
    decVec (decFp p) D (botVec p s D a u) =
      botM (decMat (decFp p) (s + D) (s + D) a) *ᵥ decVec (decFp p) D u := by
  funext i
  simp only [decVec, botVec]
  rw [getD_map_range _ _ i.2, decFp_singleton, cast_dotP]
  simp only [mulVec, dotProduct, botM, decMat]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp only [vel, decFp, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rfl

theorem botM_finset_sum {s D : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → Matrix (Fin (s + D)) (Fin (s + D)) (ZMod p)) :
    botM (∑ q ∈ S, f q) = ∑ q ∈ S, botM (f q) := by
  ext i l
  simp [botM, Matrix.sum_apply]

/-- **The vectors `cvecs` compute `ψ ∘ coefL`.** -/
theorem psiL_coefL (U : List FVec) (γ : Fin (r * AB.length) → ZMod p) :
    psiL (fun j : Fin r => uN D U j) (coefL s D r AB γ) =
      ∑ q ∈ Finset.range (r * AB.length),
        vv γ q • (botM (aM s D AB (q % AB.length)) *ᵥ uN D U (q / AB.length)) := by
  rw [psiL_apply]
  simp only [coefL_apply, botM_finset_sum, Matrix.sum_mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' : q / AB.length < r :=
    (Nat.div_lt_iff_lt_mul (pos_of_lt_mul (Finset.mem_range.1 hq))).2 (Finset.mem_range.1 hq)
  rw [Finset.sum_eq_single ⟨q / AB.length, hq'⟩]
  · rw [ite_eq_left rfl, botM_smul, Matrix.smul_mulVec]
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (Fin.ext h.symm))]
    exact Matrix.zero_mulVec _
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The listed vectors `cvecs` decode to `ψ(a_k in slot j)`. -/
theorem decVec_cvecs (U : List FVec) {q : ℕ} (hq : q < U.length * AB.length) :
    decVec (decFp p) D ((cvecs p s D AB U).getD q []) =
      botM (aM s D AB (q % AB.length)) *ᵥ uN D U (q / AB.length) := by
  rw [cvecs, getD_map_range _ _ hq, decVec_botVec]
  rfl

/-- **The rows of `qMat` vanish on `γ` iff `Σ_q γ_q c_q ∈ P`.** -/
theorem mulVec_qMat_eq_zero_iff (Pl CV : List FVec) {m : ℕ} (hm : CV.length = m)
    (γ : Fin m → ZMod p) :
    decMat (decFp p) (annL p D Pl).length m (qMat p D Pl CV) *ᵥ γ = 0 ↔
      ∑ q : Fin m, γ q • decVec (decFp p) D (CV.getD q []) ∈ spanVecs (decFp p) D Pl := by
  subst hm
  rw [mem_spanVecs_iff_annL]
  set w := ∑ q : Fin CV.length, γ q • decVec (decFp p) D (CV.getD q [])
  have hrow : ∀ i (hi : i < (annL p D Pl).length),
      (decMat (decFp p) (annL p D Pl).length CV.length (qMat p D Pl CV) *ᵥ γ) ⟨i, hi⟩ =
        decVec (decFp p) D (annL p D Pl)[i] ⬝ᵥ w := by
    intro i hi
    simp only [w, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    simp only [mulVec, dotProduct, decMat, qMat]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, decFp_singleton, cast_dotP,
      List.getD_eq_getElem _ _ q.2, mul_comm]
    simp only [decVec, decFp, vel]
  constructor
  · intro h z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    rw [← hrow i hi, h]
    rfl
  · intro h
    funext i
    rw [show i = ⟨i, i.2⟩ from rfl, hrow i i.2, h _ (List.getElem_mem i.2), Pi.zero_apply]

/-- **`kerS` spans the coefficient vectors `γ` with `ψ(coefL γ) ∈ P`.** -/
theorem mem_spanVecs_kerS (U Pl : List FVec) (γ : Fin (U.length * AB.length) → ZMod p) :
    γ ∈ spanVecs (decFp p) (U.length * AB.length) (kerS p D Pl (cvecs p s D AB U)) ↔
      psiL (fun j : Fin U.length => uN D U j) (coefL s D U.length AB γ) ∈
        spanVecs (decFp p) D Pl := by
  have hlen : (cvecs p s D AB U).length = U.length * AB.length := by simp [cvecs]
  have hker := FpLA.kernel_span (p := p) (annL p D Pl).length (cvecs p s D AB U).length
    (qMat p D Pl (cvecs p s D AB U))
  rw [hlen] at hker
  rw [kerS, hlen, hker, LinearMap.mem_ker, mulVecLin_apply,
    mulVec_qMat_eq_zero_iff Pl _ hlen, psiL_coefL, ← Fin.sum_univ_eq_sum_range]
  have e : ∀ q : Fin (U.length * AB.length), γ q • decVec (decFp p) D ((cvecs p s D AB U).getD q []) =
      vv γ q • (botM (aM s D AB (q % AB.length)) *ᵥ uN D U (q / AB.length)) := by
    intro q
    rw [decVec_cvecs U q.2, vv_fin]
  simp only [e]

omit [Fact p.Prime] in
/-- The rows `x_j` of `lamM`. -/
noncomputable def xN (D : ℕ) (L : FMat) (j : ℕ) : Fin D → ZMod p := decVec (decFp p) D (L.getD j [])

/-- **`Θ v = ι((x_j · v) 1)_j`.** -/
theorem mulVec_thetaM (N : ℕ) (L : FMat) (v : Fin D → ZMod p) :
    decMat (decFp p) N D (thetaM p s r D L) *ᵥ v =
      iotaL s D r N (fun j => (xN D L j ⬝ᵥ v) • (1 : Matrix (Fin (s + D)) (Fin (s + D)) (ZMod p))) := by
  funext idx
  rw [iotaL_apply]
  by_cases hidx : (idx : ℕ) < r * s * s
  · rw [iotaF_smul_one _ hidx]
    simp only [mulVec, dotProduct, decMat, thetaM]
    rw [getD_map_range _ _ hidx]
    have e : ∀ m : Fin D, decFp p (((List.range D).map fun m => [thetaE p s L idx m]).getD m []) =
        if (idx : ℕ) % s = idx / s % s then xN D L (idx / s / s) m else 0 := by
      intro m
      rw [getD_map_range _ _ m.2, decFp_singleton, thetaE]
      split_ifs
      · rw [cast_md]; rfl
      · exact Nat.cast_zero
    simp only [e]
    split_ifs
    · rfl
    · simp
  · rw [iotaF_of_le (by omega)]
    simp only [mulVec, dotProduct, decMat, thetaM]
    rw [List.getD_eq_default _ _ (by simpa using hidx)]
    simp [decFp]

/-- A matrix with linearly independent rows is onto. -/
theorem exists_mulVec_eq {K : Type*} [Field K] {r D : ℕ} (A : Matrix (Fin r) (Fin D) K)
    (hA : LinearIndependent K A.row) (b : Fin r → K) : ∃ x, A *ᵥ x = b := by
  have hrank : A.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hA, Fintype.card_fin]
  have htop : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1 htop b
  exact ⟨x, hx⟩

/-- **The rows of `lamM` form a left inverse**: `u_k · x_j = δ_{kj}` for a listed basis `u`. -/
theorem lamM_dot (U : List FVec)
    (hU : LinearIndependent (ZMod p) fun i : Fin U.length => decVec (decFp p) D U[i])
    (j k : Fin U.length) :
    uN (p := p) D U k ⬝ᵥ xN (p := p) D (lamM p D U) j = if k = j then 1 else 0 := by
  have hrow : (decMat (decFp p) U.length D U).row = fun i : Fin U.length => decVec (decFp p) D U[i] := by
    funext i m
    simp only [Matrix.row, decMat, decVec]
    rw [List.getD_eq_getElem _ _ i.2]
    rfl
  have hsol : ∃ x, FpLA.solve p U.length D U (unitV U.length j) = some x := by
    rcases hs : FpLA.solve p U.length D U (unitV U.length j) with _ | x
    · obtain ⟨x, hx⟩ := exists_mulVec_eq (decMat (decFp p) U.length D U) (hrow ▸ hU)
        (decVec (decFp p) U.length (unitV U.length j))
      exact absurd ⟨x, hx⟩ ((FpLA.solve_eq_none_iff U.length D U _).1 hs)
    · exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := hsol
  have hxN : xN D (lamM p D U) j = decVec (decFp p) D x := by
    rw [xN, lamM, getD_map_range _ _ j.2, hx, Option.getD_some]
  have h := congrFun (FpLA.solve_some hx).1 k
  rw [decVec_unitV _ _ j.2, Fin.eta] at h
  rw [hxN]
  simp only [mulVec, dotProduct, decMat, decVec] at h
  simp only [uN, dotProduct, decVec]
  rw [h, Pi.single_apply]

/-- **`ψ` of the section is the identity on `N₂`**: for `v` in the span of a listed basis `u`,
`Σ_j (x_j · v) u_j = v`. -/
theorem sum_lamM_smul (U : List FVec)
    (hU : LinearIndependent (ZMod p) fun i : Fin U.length => decVec (decFp p) D U[i])
    {v : Fin D → ZMod p} (hv : v ∈ spanVecs (decFp p) D U) :
    ∑ j : Fin U.length, (xN (p := p) D (lamM p D U) j ⬝ᵥ v) • uN (p := p) D U j = v := by
  have hspan : spanVecs (decFp p) D U =
      Submodule.span (ZMod p) (Set.range fun k : Fin U.length => uN (p := p) D U k) := by
    rw [spanVecs]
    congr 1
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
      exact ⟨⟨k, hk⟩, by simp only [uN]; rw [List.getD_eq_getElem _ _ hk]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨U[k], List.getElem_mem k.2, by simp only [uN]; rw [List.getD_eq_getElem _ _ k.2]; rfl⟩
  rw [hspan] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 hv
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [dotProduct_sum]
  have e : ∀ k : Fin U.length, xN (p := p) D (lamM p D U) j ⬝ᵥ (c k • uN (p := p) D U k) =
      if j = k then c k else 0 := by
    intro k
    rw [dotProduct_smul, dotProduct_comm, lamM_dot U hU j k, smul_eq_mul]
    by_cases h : j = k
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_ite_eq]
  simp

end Decode

end GroupIso.ThreeTensor.Alg4
