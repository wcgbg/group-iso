import GroupIso.Deg2.W4Bridge.NatSpec1
import GroupIso.Deg2.W4Bridge.Blocks

/-!
# The natural modules of a classical core: faithfulness and the budget

Correctness of `nmAlg` (`thm:deg3`, `tensor:completing-equation-m`): the natural modules of an active
factor span it (`iSup_blkIdxOf`) and their dimensions add up to its dimension
(`sum_ndK_blkIdxOf`); an element of `H_D` acting trivially on the natural modules acts trivially on
every factor module (`natFaithful`); and `p^{Σ dim X_k} ≤ budget` (`natBudget`). Not a numbered
environment; all proved.
-/

namespace GroupIso.W4Bridge

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg GroupIso.Deg2 GroupIso.Deg2.Alg
  GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 Matrix

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {f : CallSt} {gD : List (List ℕ)}

/-- **The natural representations, with column matrices indexed by any factor** (only the
factor of the natural module matters). -/
theorem natBlockRep' [Fact R.p.Prime] (hmemb : MembOK' memb) (hf : Pre f R)
    (hgp : PermsOK f.1.m gD) (hle : genGroup f.1.m gD ≤ f.1.H) (hcore : CoreSub R f gD)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) :
    ∃ (C : (i k : ℕ) → Matrix (Fin (f.1.d i)) (Fin (ndK memb f gD k)) (ZMod R.p))
      (N : (k : ℕ) → genGroup f.1.m gD →* Matrix (Fin (ndK memb f gD k)) (Fin (ndK memb f gD k))
        (ZMod R.p)),
      NatRepOKp memb R f gD N ∧
      ∀ k < (natBlocks (nmData memb (f, gD))).length, ∀ i, (blkK memb f gD k).1 = i →
        Function.Injective (Matrix.mulVecLin (C i k)) ∧
        LinearMap.range (Matrix.mulVecLin (C i k)) =
          spanVecs (decFp R.p) (f.1.d i) (blkK memb f gD k).2 ∧
        ∀ g, C i k * N k g = θD hle ρ i g * C i k := by
  classical
  obtain ⟨C₀, N, hCN⟩ := natBlockRep hmemb hf hgp hle hcore hρ
  refine ⟨fun i k => if h : (blkK memb f gD k).1 = i then h ▸ C₀ k else 0, N,
    natRepOKp_N hmemb hf hle hρ fun k hk => (hCN k hk).2.2.2, fun k hk i hi => ?_⟩
  subst hi
  simp only [dite_true]
  exact ⟨(hCN k hk).1, (hCN k hk).2.1, (hCN k hk).2.2.1⟩

/-- The blocks of the active factor `i` are the natural modules with index in `blkIdxOf`. -/
theorem exists_blkIdxOf {i : ℕ} (hi : i ∈ actIdx (nmData memb (f, gD))) {j : ℕ}
    (hj : j < (facDec (nmData memb (f, gD)) i).2.2) :
    ∃ k ∈ blkIdxOf (nmData memb (f, gD)) i,
      blkK memb f gD k = (i, blkOf (facDec (nmData memb (f, gD)) i) j) := by
  have hmem : (i, blkOf (facDec (nmData memb (f, gD)) i) j) ∈
      (blkIdxOf (nmData memb (f, gD)) i).map fun k => (natBlocks (nmData memb (f, gD))).getD k (0, []) := by
    rw [map_blkIdxOf]
    simp only [hi, ↓reduceIte]
    exact mem_blocksAt.2 ⟨j, hj, rfl⟩
  obtain ⟨k, hk, hke⟩ := List.mem_map.1 hmem
  exact ⟨k, hk, hke⟩

/-- **The natural modules of an active factor span it.** -/
theorem iSup_blkIdxOf [Fact R.p.Prime] (hmemb : MembOK' memb) (hf : Pre f R)
    (hgp : PermsOK f.1.m gD) (hle : genGroup f.1.m gD ≤ f.1.H) (hcore : CoreSub R f gD)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) {i : ℕ} (hi : i ∈ actIdx (nmData memb (f, gD))) :
    ⨆ k ∈ blkIdxOf (nmData memb (f, gD)) i,
      spanVecs (decFp R.p) (f.1.d i) (blkK memb f gD k).2 = ⊤ := by
  obtain ⟨hD, -, htop⟩ := decomp_active hmemb hf hgp hle hcore hρ hi
  rw [eq_top_iff, ← iSup_blkOf hD htop]
  refine iSup₂_le fun j hj => ?_
  obtain ⟨k, hk, hke⟩ := exists_blkIdxOf hi (List.mem_range.1 hj)
  refine le_iSup₂_of_le k hk ?_
  rw [hke]

theorem shapeDim_singles (nd : ℕ → ℕ) (ks : List ℕ) :
    shapeDim nd (ks.map single) = (ks.map nd).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change compDim nd (single k) + shapeDim nd (ks.map single) = _
    rw [ih, compDim_single, List.map_cons, List.sum_cons]

/-- **The dimensions of the natural modules of an active factor add up to its dimension.** -/
theorem sum_ndK_blkIdxOf [Fact R.p.Prime] (hmemb : MembOK' memb) (hf : Pre f R)
    (hgp : PermsOK f.1.m gD) (hle : genGroup f.1.m gD ≤ f.1.H) (hcore : CoreSub R f gD)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) {i : ℕ} (hi : i ∈ actIdx (nmData memb (f, gD))) :
    ((blkIdxOf (nmData memb (f, gD)) i).map (ndK memb f gD)).sum = f.1.d i := by
  obtain ⟨hD, hlen, -⟩ := decomp_active hmemb hf hgp hle hcore hρ hi
  have e1 : (blkIdxOf (nmData memb (f, gD)) i).map (ndK memb f gD) =
      ((blkIdxOf (nmData memb (f, gD)) i).map (blkK memb f gD)).map fun ib => ib.2.length := by
    rw [List.map_map]
    refine List.map_congr_left fun k hk => ?_
    exact (ndK_eq (lt_of_mem_blkIdxOf hk)).symm
  rw [e1, map_blkIdxOf]
  simp only [hi, ↓reduceIte]
  rw [← hlen, ← sum_length_blkOf hD]
  simp [blocksAt, List.map_map, Function.comp_def]

/-- An endomorphism fixing every vector of a family of spans covering the space is the
identity. -/
theorem eq_one_of_fix {p a : ℕ} {A : Matrix (Fin a) (Fin a) (ZMod p)} {ι : Type*}
    {S : ι → Submodule (ZMod p) (Fin a → ZMod p)} {s : List ι} (hS : ⨆ k ∈ s, S k = ⊤)
    (h : ∀ k ∈ s, ∀ v ∈ S k, A *ᵥ v = v) : A = 1 := by
  have hall : ∀ v, A *ᵥ v = v := by
    intro v
    have hv : v ∈ ⨆ k ∈ s, S k := by rw [hS]; exact Submodule.mem_top
    let T : Submodule (ZMod p) (Fin a → ZMod p) :=
      { carrier := {v | A *ᵥ v = v}
        add_mem' := fun {v w} hv hw => by
          simp only [Set.mem_ofPred_eq] at hv hw ⊢; rw [Matrix.mulVec_add, hv, hw]
        zero_mem' := by simp
        smul_mem' := fun c v hv => by
          simp only [Set.mem_ofPred_eq] at hv ⊢; rw [Matrix.mulVec_smul, hv] }
    have hle : (⨆ k ∈ s, S k) ≤ T := iSup₂_le fun k hk w hw => h k hk w hw
    exact hle hv
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [hall, Matrix.one_mulVec]

/-- **Faithfulness on the factor modules** (`tensor:completing-equation-m`): an element of `H_D` acting
trivially on every natural module acts trivially on every factor module (the natural modules
span the active factors, and `H_D` fixes the auxiliary ones). -/
theorem natFaithful (hmemb : MembOK' memb) (hf : Pre f R) (hgp : PermsOK f.1.m gD)
    (hle : genGroup f.1.m gD ≤ f.1.H) (hcore : CoreSub R f gD)
    (ρN : (k : ℕ) → genGroup f.1.m gD →* Matrix (Fin (ndK memb f gD k)) (Fin (ndK memb f gD k))
      (ZMod R.p)) (hρN : NatRepOKp memb R f gD ρN) (g : genGroup f.1.m gD)
    (hg : ∀ k < (nmAlg memb (f, gD)).1.length, ρN k g = 1)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))
    (hρ : f.1.RepOK (decFp R.p) ρ) (h : f.1.H) (hh : h.1 = g.1) (i : ℕ) : ρ i h = 1 := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hhg : h = Subgroup.inclusion hle g := Subtype.ext hh
  by_cases hi : i < nmod f
  · by_cases hk : kindOf f i = 0
    · have hia : i ∈ actIdx (nmData memb (f, gD)) := by
        rw [mem_actIdx]
        exact ⟨hi, hk⟩
      obtain ⟨C, N, hN, hC⟩ := natBlockRep' hmemb hf hgp hle hcore hρ
      have hθ : θD hle ρ i g = 1 := by
        have hS := iSup_blkIdxOf hmemb hf hgp hle hcore hρ hia
        refine eq_one_of_fix (S := fun k => spanVecs (decFp R.p) (f.1.d i) (blkK memb f gD k).2)
          (s := blkIdxOf (nmData memb (f, gD)) i) hS fun k hk v hv => ?_
        have hkl := lt_of_mem_blkIdxOf hk
        obtain ⟨-, hr, hint⟩ := hC k hkl i (fst_of_mem_blkIdxOf hk)
        rw [← hr] at hv
        obtain ⟨y, rfl⟩ := hv
        have hNk : N k g = 1 := by
          rw [← natRepOKp_unique hρN hN (length_natDims ▸ hkl)]
          exact hg k (length_natDims ▸ hkl)
        have := hint g
        rw [hNk, Matrix.mul_one] at this
        simp only [Matrix.mulVecLin_apply]
        rw [Matrix.mulVec_mulVec, ← this]
      rw [hhg]
      exact hθ
    · have hk1 : kindOf f (⟨i, hi⟩ : Fin (nmod f)) = 1 := by
        have := hf.book.kind_le i hi
        show kindOf f i = 1
        omega
      obtain ⟨haux, -⟩ := hcore ρ hρ
      have h1 := haux h (by rw [hh]; exact g.2)
      have := congrArg (fun y : ActTgt R f =>
        ((y ⟨i, hi⟩ : (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))ˣ) :
          Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))) h1
      simp only [W3R4.auxImage_apply_val, hk1, ↓reduceIte] at this
      exact this
  · exact matrix_subsingleton' (W3R4.d_eq_zero_of_ge hi) _ _

theorem sum_getD_range_le (l : List ℕ) (P : ℕ → Bool) :
    (((List.range l.length).filter P).map fun i => l.getD i 0).sum ≤ l.sum := by
  have h1 : (((List.range l.length).filter P).map fun i => l.getD i 0).sum ≤
      ((List.range l.length).map fun i => l.getD i 0).sum :=
    ((List.filter_sublist).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  refine h1.trans (le_of_eq ?_)
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ (by simpa using h1)

/-- **The natural modules have total dimension at most that of the factor modules**, so
`p^{Σ dim X_k} ≤ budget`. -/
theorem natBudget (hmemb : MembOK' memb) (hf : Pre f R) (hgp : PermsOK f.1.m gD)
    (hle : genGroup f.1.m gD ≤ f.1.H) (hcore : CoreSub R f gD) :
    f.1.field.p ^ (nmAlg memb (f, gD)).1.sum ≤ f.1.budget := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  obtain ⟨ρ, hρ⟩ := hf.valid.rep
  have hsum : (nmAlg memb (f, gD)).1.sum =
      ((actIdx (nmData memb (f, gD))).map fun i => f.1.d i).sum := by
    show ((natBlocks (nmData memb (f, gD))).map fun ib => ib.2.length).sum = _
    simp only [natBlocks, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨hD, hlen, -⟩ := decomp_active hmemb hf hgp hle hcore hρ hi
    simp only [Function.comp_def]
    rw [← hlen, ← sum_length_blkOf hD]
    simp [blocksAt, Function.comp_def]
  have hb := hf.valid.budget
  rw [field_deg hf, one_mul] at hb
  refine le_trans (Nat.pow_le_pow_right (by rw [field_p hf]; exact hf.prime.pos) ?_) hb
  rw [hsum]
  exact sum_getD_range_le f.1.dims _

end GroupIso.W4Bridge
