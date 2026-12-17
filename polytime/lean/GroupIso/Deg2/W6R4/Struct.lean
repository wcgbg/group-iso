import GroupIso.Deg2.W6R4.LinParts

/-!
# Step L2: the shape of the output of the recognition

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`), `sec:deg2-classical`. In the setting of
`Deg2/W6R4/Setup.lean`: the fields of `W5R4.RecSpec` other than `lin` for the output of the
recognition algorithm: the recognized central product is valid and stable with `C = 1`; the labels
are distinct and name factors; the pieces fill the active factor modules; the listed matrices are
well formed; the budget bounds. Not a numbered environment; all proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.W3R4 GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg
  GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg GroupIso.W4Bridge GroupIso.W5R4 Matrix

/-! ### Well-formed listed matrices -/

section WF

variable {p : ℕ} [hp : Fact p.Prime]

theorem compEntry_lt (dims : List ℕ) (as ais : List FMat) (c : List (ℕ × Bool × ℕ)) (i j : ℕ) :
    FpA.compEntry p dims as ais c i j < p := by
  unfold FpA.compEntry
  have key : ∀ (l : List (ℕ × Bool × ℕ)) (st : ℕ × ℕ × ℕ), st.2.2 < p →
      (l.foldl (FpA.compStep p dims as ais) st).2.2 < p := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons f l ih => intro st _; exact ih _ (FpA.md_lt _)
  exact key _ _ (FpA.md_lt _)

theorem shapeEntry_lt (D : ℕ) (dims : List ℕ) (as ais : List FMat)
    (shape : List (List (ℕ × Bool × ℕ))) (i j : ℕ) :
    FpA.shapeEntry p D dims as ais shape i j < p := by
  unfold FpA.shapeEntry
  have key : ∀ (l : List (List (ℕ × Bool × ℕ))) (st : ℕ × ℕ), st.2 < p →
      (l.foldl (FpA.shapeStep p D dims as ais i j) st).2 < p := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons c l ih =>
      intro st h
      refine ih _ ?_
      simp only [FpA.shapeStep]
      split_ifs
      · exact compEntry_lt _ _ _ _ _ _
      · exact h
  exact key _ _ hp.out.pos

theorem wf_tensorMatP (D : ℕ) (dims : List ℕ) (as ais : List FMat)
    (shape : List (List (ℕ × Bool × ℕ))) :
    WellFormedMat p 1 D D (FpA.tensorMatP p D dims as ais shape) := by
  refine ⟨by simp [FpA.tensorMatP], fun r hr => ?_⟩
  simp only [FpA.tensorMatP, List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨j, -, rfl⟩ := he
  exact ⟨rfl, fun a ha => by
    simp only [List.mem_singleton] at ha
    exact ha ▸ shapeEntry_lt _ _ _ _ _ _ _⟩

theorem wf_idMatP' (d : ℕ) : WellFormedMat p 1 d d (FpA.idMatP p d) := by
  refine ⟨by simp [FpA.idMatP], fun r hr => ?_⟩
  simp only [FpA.idMatP, List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨j, -, rfl⟩ := he
  exact ⟨rfl, fun a ha => by
    simp only [List.mem_singleton] at ha
    exact ha ▸ FpA.md_lt _⟩

theorem wf_matInvP' (d : ℕ) (A : FMat) : WellFormedMat p 1 d d (FpA.matInvP p d A) := by
  refine ⟨by simp [FpA.matInvP], fun r hr => ?_⟩
  simp only [FpA.matInvP, List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨j, -, rfl⟩ := he
  exact ⟨rfl, fun a ha => by
    simp only [List.mem_singleton] at ha
    exact ha ▸ FpA.md_lt _⟩

theorem dotRow_lt' (A : FMat) (i : ℕ) (v : FVec) (n : ℕ) : dotRow p A i v n < p := by
  have hp1 : max p 1 = p := max_eq_left hp.out.one_lt.le
  unfold dotRow
  have key : ∀ (l : List ℕ) (init : ℕ), init < p →
      l.foldl (fun acc j => (acc + FpLA.entry p A i j * velt v j) % max p 1) init < p := by
    intro l
    induction l with
    | nil => intro init h; exact h
    | cons a l ih => intro init _; exact ih _ (by rw [hp1]; exact Nat.mod_lt _ hp.out.pos)
  exact key _ _ hp.out.pos

omit hp in
/-- Column matrices of vectors with entries below `p`. -/
theorem wf_colsMatR {N : ℕ} {vs : List FVec} (hlen : vs.length = N)
    (hv : ∀ v ∈ vs, ∀ k, velt v k < p) : WellFormedMat p 1 N N (colsMatR N vs) := by
  refine ⟨by simp [colsMatR], fun r hr => ?_⟩
  simp only [colsMatR, List.mem_map, List.mem_range] at hr
  obtain ⟨k, -, rfl⟩ := hr
  refine ⟨by simp [hlen], fun e he => ?_⟩
  simp only [List.mem_map] at he
  obtain ⟨v, hvm, rfl⟩ := he
  exact ⟨rfl, fun a ha => by
    simp only [List.mem_singleton] at ha
    exact ha ▸ hv v hvm k⟩

theorem velt_mulVecF_lt (n : ℕ) (A : FMat) (w : FVec) (k : ℕ) : velt (mulVecF p n A w) k < p := by
  unfold velt mulVecF
  by_cases hk : k < n
  · rw [FqLA.getD_map_range _ _ _ hk]
    exact dotRow_lt' _ _ _ _
  · rw [List.getD_eq_default _ _ (by simpa using hk)]
    exact hp.out.pos

end WF

namespace Setup

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt} {ordA : PermGrp → ℕ}
  (s : Setup memb ordA R φ)
include s

omit s in
theorem active_of {i : ℕ} (hi : i < nmod φ) (hk : kindOf φ i = 0) : i ∈ actIdx (xOf memb φ) :=
  (active_iff).2 ⟨hi, hk⟩

omit s in
/-- The pieces of an active factor module, as listed. -/
theorem pieceSizes_eq {i : ℕ} (hi : i < nmod φ) :
    pieceSizes (rcg ordA memb φ) i = pszs ordA (xOf memb φ) i := by
  have hi' : i < (xOf memb φ).2.1.length := hi
  have hbl : (rcg ordA memb φ).bl.getD i [] = (modBlks (xOf memb φ) i).map (labIdx ordA (xOf memb φ)) := by
    rw [rcg_bl]; exact FpA.getD_map_range _ _ hi'
  unfold pieceSizes pszs
  rw [hbl, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  obtain ⟨hk', -⟩ := (mem_modBlks).1 hk
  obtain ⟨h1, h2⟩ := labIdx_spec ordA (xOf memb φ) hk'
  show ldimOf (rcg ordA memb φ) (labIdx ordA (xOf memb φ) k) = _
  rw [ldimOf, rcg_ldims, getD_map_of_lt _ _ _ 0 h1, h2]

theorem E_wf {i : ℕ} (hi : i < nmod φ) (hk : kindOf φ i = 0) :
    WellFormedMat R.p 1 (φ.1.d i) (φ.1.d i) ((rcg ordA memb φ).E.getD i []) ∧
      WellFormedMat R.p 1 (φ.1.d i) (φ.1.d i) ((rcg ordA memb φ).Einv.getD i []) := by
  have := s.prime
  have hi' : i < (xOf memb φ).2.1.length := hi
  have hia := active_of (memb := memb) hi hk
  rw [rcg_E, rcg_Einv, FpA.getD_map_range _ _ hi', FpA.getD_map_range _ _ hi']
  refine ⟨?_, ?_⟩
  · unfold EOf; rw [s.x1, dmod_eq]; exact wf_matInvP' _ _
  · unfold EinvOf
    rw [dmod_eq]
    refine wf_colsMatR ?_ fun v hv k => ?_
    · rw [List.length_flatMap, ← s.sum_pszs hia, pszs_eq]
    · simp only [List.mem_flatMap, pieceVecs, List.mem_map, List.mem_range] at hv
      obtain ⟨_, -, m, -, rfl⟩ := hv
      rw [s.x1]
      exact velt_mulVecF_lt _ _ _ _

theorem E_inv {i : ℕ} (hi : i < nmod φ) (hk : kindOf φ i = 0) :
    decMat (decFp R.p) (φ.1.d i) (φ.1.d i) ((rcg ordA memb φ).E.getD i []) *
      decMat (decFp R.p) (φ.1.d i) (φ.1.d i) ((rcg ordA memb φ).Einv.getD i []) = 1 := by
  have := s.prime
  have hi' : i < (xOf memb φ).2.1.length := hi
  have hia := active_of (memb := memb) hi hk
  rw [rcg_E, rcg_Einv, FpA.getD_map_range _ _ hi', FpA.getD_map_range _ _ hi', s.EOf_dec hia]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (s.Pm_isUnit hia))

omit s in
theorem rcg_cp : (rcg ordA memb φ).cp = cpOf ordA (xOf memb φ) := rfl

omit s in
theorem mem_gensIdx {jg : ℕ × ℕ} (h : jg ∈ gensIdx ordA (xOf memb φ)) :
    jg.1 < nfac ordA (xOf memb φ) ∧ jg.2 < ngen (xOf memb φ) := by
  unfold gensIdx at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨j, hj, g, hg, rfl⟩ := h
  exact ⟨hj, hg⟩

omit s in
theorem ngens_cp : ngens (rcg ordA memb φ).cp = nfac ordA (xOf memb φ) * ngen (xOf memb φ) := by
  rw [ngens, rcg_cp]
  simp only [cpOf, List.map_map]
  rw [show ((fun F : ClassicalFactor => F.gens.length) ∘ facOf ordA (xOf memb φ)) =
    fun _ => ngen (xOf memb φ) from funext fun j => facOf_gens_len j]
  simp

/-- The factors of the recognized central product are valid and stable. -/
theorem cp_facts : (rcg ordA memb φ).cp.Valid R.p ∧ (∀ F ∈ (rcg ordA memb φ).cp.factors, F.Stable) ∧
    (rcg ordA memb φ).cp.centre = [] := by
  have := s.prime
  have key : ∀ F ∈ (rcg ordA memb φ).cp.factors, (F.Valid ∧ F.field.p = R.p) ∧ F.Stable := by
    intro F hF
    rw [rcg_cp] at hF
    simp only [cpOf, List.mem_map, List.mem_range] at hF
    obtain ⟨j, hj, rfl⟩ := hF
    obtain ⟨hv, hst, hp, -⟩ := s.fac (s.bd (nbk_pos hj)) hj
    exact ⟨⟨hv, hp⟩, hst⟩
  refine ⟨⟨fun F hF => (key F hF).1, fun l hl => ?_, fun l hl => ?_⟩, fun F hF => (key F hF).2, rfl⟩
  · exact absurd hl (by rw [rcg_cp]; exact List.not_mem_nil)
  · exact absurd hl (by rw [rcg_cp]; exact List.not_mem_nil)

/-- The dimension of the natural module of a factor is that of its representative. -/
theorem primeDim_eq {j : ℕ} (hj : j < nfac ordA (xOf memb φ)) :
    (facOf ordA (xOf memb φ) j).primeDim = ndk (xOf memb φ) (repJ ordA (xOf memb φ) j) := by
  have := s.prime
  obtain ⟨hv, -, hp, -, hbij, -⟩ := s.fac (s.bd (nbk_pos hj)) hj
  set F := facOf ordA (xOf memb φ) j
  have : Fact F.field.p.Prime := ⟨hv.field.prime⟩
  have : Fact (Irreducible F.field.toPoly) := ⟨hv.field.irreducible⟩
  have : Module.Finite (ZMod F.field.p) F.K := Module.Finite.of_basis (FqLA.powBasis hv.field)
  have : Finite F.K := Module.finite_of_finite (ZMod F.field.p)
  let _ : Fintype F.K := Fintype.ofFinite _
  have hc := Fintype.card_congr (Equiv.ofBijective _ hbij)
  have hK : Fintype.card F.K = F.field.p ^ F.field.deg := by
    rw [Module.card_fintype (FqLA.powBasis hv.field), ZMod.card, Fintype.card_fin]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, hK, hp, ← pow_mul] at hc
  unfold ClassicalFactor.primeDim
  exact (Nat.pow_right_injective (Fact.out : R.p.Prime).two_le hc).symm

omit s in
theorem sum_le_natDims {l : List ℕ} (hl : l.Sublist (List.range (nbk (xOf memb φ)))) :
    (l.map (ndk (xOf memb φ))).sum ≤ (nmAlg memb (φ, φ.1.gens)).1.sum := by
  have e : (nmAlg memb (φ, φ.1.gens)).1 = (List.range (nbk (xOf memb φ))).map (ndk (xOf memb φ)) := by
    show ((natBlocks (xOf memb φ)).map fun ib => ib.2.length) = _
    refine List.ext_getElem (by simp [nbk]) fun k h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at h2
    rw [ndk_eq_getD _ _ h2, List.getElem_map]
  rw [e]
  exact (hl.map _).sum_le_sum fun _ _ => Nat.zero_le _

theorem budget_facts : R.p ^ (rcg ordA memb φ).ldims.sum ≤ φ.1.budget ∧
    R.p ^ (rcg ordA memb φ).cp.dim ≤ φ.1.budget := by
  have := s.prime
  have hb := natBudget s.hmemb s.hf s.hf.valid.perms (le_H φ) (coreSub_gens s.hcg)
  rw [field_p s.hf] at hb
  have hmono := fun {a b : ℕ} (h : a ≤ b) => Nat.pow_le_pow_right (Fact.out : R.p.Prime).pos h
  refine ⟨le_trans (hmono ?_) hb, le_trans (hmono ?_) hb⟩
  · rw [rcg_ldims]
    exact sum_le_natDims List.filter_sublist
  · rw [rcg_cp, CentralProductPres.dim]
    simp only [cpOf, List.map_map]
    have e : (List.map (ClassicalFactor.primeDim ∘ facOf ordA (xOf memb φ))
        (List.range (nfac ordA (xOf memb φ)))) = (reps ordA (xOf memb φ)).map (ndk (xOf memb φ)) := by
      refine List.ext_getElem (by simp [nfac]) fun j h1 h2 => ?_
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
      rw [s.primeDim_eq h1]
      unfold repJ
      rw [List.getD_eq_getElem _ _ h1]
      rfl
    rw [e]
    exact sum_le_natDims List.filter_sublist

end Setup

end GroupIso.W6R4
