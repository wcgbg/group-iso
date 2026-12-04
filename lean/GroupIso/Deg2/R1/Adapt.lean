import GroupIso.Deg2.R1.AdaptAbs
import GroupIso.MatrixGroup.Alg.FlagSpec
import GroupIso.MatrixGroup.Alg.OrbitSpec

/-!
# The adapted basis of a flag

`matrix:step-1-invariant-subspaces-imprimitive-systems`, `thm:group-1` (greedy bases). For the terms `F_0, …, F_{ℓ-1}` of a flag
`0 = V_0 < V_1 < ⋯ < V_ℓ` (`V_{j+1} = span F_j`), the fold `adBasis` concatenates greedy bases of
`V_{j+1}` modulo `V_j`, at level `j`. The result is linearly independent, and its vectors of level
below `j` span `V_j` (`adBasis_inv`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg Module Matrix

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v

/-- **Concatenation of independent lists**: `L` independent and `S` independent modulo `span L`
give `L ++ S` independent. -/
theorem linIndep_append_mod (L S : List FVec)
    (hL : LinearIndependent (ZMod p) fun i : Fin L.length => V[d] L[i])
    (hS : LinearIndependent (ZMod p) fun i : Fin S.length => (vecSpan p d L).mkQ (V[d] S[i])) :
    LinearIndependent (ZMod p) fun i : Fin (L ++ S).length => V[d] (L ++ S)[i] := by
  set M' := vecSpan p d L
  let f : Fin L.length → M' := fun i => ⟨V[d] L[i], mem_vecSpan_of_mem (List.getElem_mem _)⟩
  have hf : LinearIndependent (ZMod p) f := LinearIndependent.of_comp M'.subtype hL
  have h := hf.sumElim_of_quotient (fun i : Fin S.length => V[d] S[i]) hS
  let e : Fin (L ++ S).length ≃ Fin L.length ⊕ Fin S.length :=
    (finCongr (List.length_append)).trans finSumFinEquiv.symm
  have he : (fun i : Fin (L ++ S).length => V[d] (L ++ S)[i]) =
      (Sum.elim (fun i => (f i : Fin d → ZMod p)) fun i : Fin S.length => V[d] S[i]) ∘ e := by
    funext i
    obtain ⟨i, hi⟩ := i
    have hi' : i < L.length + S.length := by simpa using hi
    simp only [Function.comp_apply, e, Equiv.trans_apply, finCongr_apply]
    by_cases h1 : i < L.length
    · have : (Fin.cast List.length_append ⟨i, hi⟩ : Fin (L.length + S.length)) =
          Fin.castAdd S.length ⟨i, h1⟩ := rfl
      rw [this, finSumFinEquiv_symm_apply_castAdd]
      simp only [Sum.elim_inl, f, Fin.getElem_fin]
      rw [List.getElem_append_left h1]
    · have : (Fin.cast List.length_append ⟨i, hi⟩ : Fin (L.length + S.length)) =
          Fin.natAdd L.length ⟨i - L.length, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [this, finSumFinEquiv_symm_apply_natAdd]
      simp only [Sum.elim_inr, Fin.getElem_fin]
      rw [List.getElem_append_right (by omega)]
  rw [he]
  exact h.comp e e.injective

/-- The span of the adapted vectors of level below `j`. -/
def lowSpan (p d : ℕ) (st : List FVec × List ℕ) (j : ℕ) : Submodule (ZMod p) (Fin d → ZMod p) :=
  Submodule.span (ZMod p)
    ((fun k => decVec (decFp p) d (st.1.getD k [])) '' {k | k < st.1.length ∧ st.2.getD k 0 < j})

/-- The invariant of the adapted basis after `j` flag terms. -/
structure AdInv (F : List (List FVec)) (j : ℕ) (st : List FVec × List ℕ) : Prop where
  len : st.2.length = st.1.length
  li : LinearIndependent (ZMod p) fun i : Fin st.1.length => V[d] st.1[i]
  lev : ∀ k < st.1.length, st.2.getD k 0 < j
  span : ∀ j' ≤ j, lowSpan p d st j' = FlagOut.flag p d (F, []) j'

omit [Fact p.Prime] in
theorem lowSpan_all {st : List FVec × List ℕ} {j : ℕ} (h : ∀ k < st.1.length, st.2.getD k 0 < j) :
    lowSpan p d st j = vecSpan p d st.1 := by
  unfold lowSpan vecSpan spanVecs
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, ⟨hk, -⟩, rfl⟩
    exact ⟨_, getD_mem_of_lt hk [], rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
    exact ⟨k, ⟨hk, h k hk⟩, by rw [List.getD_eq_getElem _ _ hk]⟩

theorem adInv_zero (F : List (List FVec)) : AdInv (p := p) (d := d) F 0 ([], []) := by
  refine ⟨rfl, ?_, fun k hk => by simp at hk, fun j' hj' => ?_⟩
  · have : IsEmpty (Fin ([] : List FVec).length) := Fin.isEmpty'
    exact linearIndependent_empty_type
  · have : j' = 0 := by omega
    subst this
    unfold lowSpan
    simp [FlagOut.flag]

/-- **One step of the adapted basis.** -/
theorem adInv_step {F : List (List FVec)} {j : ℕ} {st : List FVec × List ℕ}
    (h : AdInv (p := p) (d := d) F j st)
    (hmono : FlagOut.flag p d (F, []) j ≤ FlagOut.flag p d (F, []) (j + 1)) :
    AdInv (p := p) (d := d) F (j + 1) (adStep p d F st j) := by
  obtain ⟨hlen, hli, hlev, hspan⟩ := h
  set S := selB p d st.1 (F.getD j []) with hS
  obtain ⟨hsub, hSli, hSspan⟩ := selB_spec (p := p) (d := d) st.1 (F.getD j [])
  have hst1 : (adStep p d F st j).1 = st.1 ++ S := rfl
  have hst2 : (adStep p d F st j).2 = st.2 ++ S.map fun _ => j := rfl
  have hget1 : ∀ k < st.1.length, (adStep p d F st j).1.getD k [] = st.1.getD k [] := by
    intro k hk
    rw [hst1, List.getD_append _ _ _ _ hk]
  have hget2 : ∀ k, (adStep p d F st j).2.getD k 0 =
      if k < st.1.length then st.2.getD k 0 else if k < st.1.length + S.length then j else 0 := by
    intro k
    rw [hst2]
    split_ifs with h1 h2
    · rw [List.getD_append _ _ _ _ (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by omega)]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
  have hlen' : (adStep p d F st j).1.length = st.1.length + S.length := by rw [hst1]; simp
  refine ⟨by rw [hst2, hst1]; simp [hlen], ?_, fun k hk => ?_, fun j' hj' => ?_⟩
  · show LinearIndependent (ZMod p) fun i : Fin (st.1 ++ S).length => V[d] (st.1 ++ S)[i]
    exact linIndep_append_mod st.1 S hli hSli
  · rw [hget2]
    rw [hlen'] at hk
    split_ifs with h1
    · have := hlev k h1; omega
    · omega
  · rcases Nat.lt_or_ge j' (j + 1) with hj | hj
    · -- the old levels
      rw [← hspan j' (by omega)]
      unfold lowSpan
      congr 1
      ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, ⟨hk, hkl⟩, rfl⟩
        rw [hget2] at hkl
        rw [hlen'] at hk
        split_ifs at hkl with h1
        · exact ⟨k, ⟨h1, hkl⟩, by rw [hget1 k h1]⟩
        · omega
      · rintro ⟨k, ⟨hk, hkl⟩, rfl⟩
        refine ⟨k, ⟨by rw [hlen']; omega, ?_⟩, by rw [hget1 k hk]⟩
        rw [hget2, ite_eq_left hk]; exact hkl
    · have hj'e : j' = j + 1 := by omega
      subst hj'e
      have hall : ∀ k < (adStep p d F st j).1.length, (adStep p d F st j).2.getD k 0 < j + 1 := by
        intro k hk
        rw [hget2]
        rw [hlen'] at hk
        split_ifs with h1
        · have := hlev k h1; omega
        · omega
      rw [lowSpan_all hall, hst1, vecSpan_append, ← lowSpan_all hlev, hspan j le_rfl]
      have hF : FlagOut.flag p d (F, []) (j + 1) = vecSpan p d (F.getD j []) := by
        simp [FlagOut.flag]
      rw [hF] at hmono ⊢
      refine le_antisymm (sup_le hmono ?_) ?_
      · rw [vecSpan_le_iff]
        intro v hv
        exact mem_vecSpan_of_mem (hsub.subset hv)
      · rw [vecSpan_le_iff]
        intro v hv
        have := hSspan v hv
        rwa [← lowSpan_all hlev, hspan j le_rfl] at this

theorem adBasis_fold (F : List (List FVec))
    (hmono : ∀ j < F.length, FlagOut.flag p d (F, []) j ≤ FlagOut.flag p d (F, []) (j + 1)) :
    ∀ j ≤ F.length, AdInv (p := p) (d := d) F j
      ((List.range j).foldl (adStep p d F) ([], [])) := by
  intro j
  induction j with
  | zero => intro _; exact adInv_zero F
  | succ j ih =>
    intro hj
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact adInv_step (ih (by omega)) (hmono j (by omega))

/-- **The adapted basis**: independent, and its vectors of level below `j` span `V_j`. -/
theorem adBasis_inv (F : List (List FVec))
    (hmono : ∀ j < F.length, FlagOut.flag p d (F, []) j ≤ FlagOut.flag p d (F, []) (j + 1)) :
    AdInv (p := p) (d := d) F F.length (adBasis p d F) :=
  adBasis_fold F hmono F.length le_rfl

end GroupIso.Deg2.R1
