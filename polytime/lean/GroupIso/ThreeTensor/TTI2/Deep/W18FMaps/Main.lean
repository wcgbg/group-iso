import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Test
import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.Cands

/-!
# The compatible field-value systems of Step T3: correctness of the list algorithm

`fsAlg_spec`: on every input of the tensor reductions with the same type, the output of
`W18FMaps.fsAlg` is the data required by `W17FMaps.field_sys_alg`: a field `𝕂 ≤ Mat_L(F_p)` (the
regular representation of the presented field), the images of the basis of `𝔽` under an embedding
`ε : 𝔽 → 𝕂`, and, for each tensor all of whose triples pass the test of Step T2, the values
`λ(eᵢ)` of a compatible field-value system (`tensor:putting-field-values-one-field`, `tensor:T3-proof`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W12Glue (TIn)
open GroupIso.W13T (sameType)
open GroupIso.W14T23 (endD fDeg aDim rDef annKer Passes pairN dT dT' opO)
open GroupIso.W15T23 (entL)
open GroupIso.W17FMaps (bAlg fd_le_bAlg op_mem_bAlg s1 s2 CompSys)
open GroupIso.MTC.Alg (rd)
open GroupIso.FqLA (getD_map_range)

/-! ### The listed fields -/

theorem getD_append_left' {α : Type*} (A B : List α) (i : ℕ) (hi : i < A.length) (d : α) :
    (A ++ B).getD i d = A.getD i d := List.getD_append _ _ _ _ hi

theorem getD_append_right' {α : Type*} (A B : List α) (i : ℕ) (d : α) :
    (A ++ B).getD (A.length + i) d = B.getD i d := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

section Polys

variable (C : ℕ) (I : QTMTInst)

theorem polysL_length : (polysL C I).length = 1 + 2 * I.d 0 + 2 * (I.d 0 * I.d 0) := by
  simp only [polysL, List.length_append, List.length_singleton, List.length_map, List.length_range]
  ring

theorem polysL_zero : (polysL C I).getD 0 [] = (qF C I).2.1.getD (jF C I) [] := by
  simp [polysL]

theorem polysL_x1 (i : ℕ) (hi : i < I.d 0) :
    (polysL C I).getD (1 + i) [] = gX C I I.x (eV (I.d 0) i, []) := by
  unfold polysL
  rw [getD_append_left' _ _ _ (by simp; omega), getD_append_left' _ _ _ (by simp; omega),
    getD_append_left' _ _ _ (by simp; omega)]
  rw [show 1 + i = ([(qF C I).2.1.getD (jF C I) []]).length + i by simp, getD_append_right',
    getD_map_range _ _ _ hi]

theorem polysL_y1 (i : ℕ) (hi : i < I.d 0) :
    (polysL C I).getD (1 + I.d 0 + i) [] = gX C I I.y (eV (I.d 0) i, []) := by
  unfold polysL
  rw [getD_append_left' _ _ _ (by simp; omega), getD_append_left' _ _ _ (by simp; omega)]
  rw [show 1 + I.d 0 + i = ([(qF C I).2.1.getD (jF C I) []] ++
    (List.range (I.d 0)).map fun i => gX C I I.x (eV (I.d 0) i, [])).length + i by simp; ring,
    getD_append_right', getD_map_range _ _ _ hi]

theorem polysL_x2 (k i : ℕ) (hk : k < I.d 0) (hi : i < I.d 0) :
    (polysL C I).getD (1 + 2 * I.d 0 + k * I.d 0 + i) [] =
      gX C I I.x (eV (I.d 0) k, eV (I.d 0) i) := by
  have ht : k * I.d 0 + i < I.d 0 * I.d 0 := by nlinarith
  unfold polysL
  rw [getD_append_left' _ _ _ (by simp; omega)]
  rw [show 1 + 2 * I.d 0 + k * I.d 0 + i = ([(qF C I).2.1.getD (jF C I) []] ++
    ((List.range (I.d 0)).map fun i => gX C I I.x (eV (I.d 0) i, [])) ++
    ((List.range (I.d 0)).map fun i => gX C I I.y (eV (I.d 0) i, []))).length + (k * I.d 0 + i)
    by simp; ring, getD_append_right', getD_map_range _ _ _ ht]
  have h1 : (k * I.d 0 + i) / I.d 0 = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
  have h2 : (k * I.d 0 + i) % I.d 0 = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [h1, h2]

theorem polysL_y2 (k i : ℕ) (hk : k < I.d 0) (hi : i < I.d 0) :
    (polysL C I).getD (1 + 2 * I.d 0 + I.d 0 * I.d 0 + k * I.d 0 + i) [] =
      gX C I I.y (eV (I.d 0) k, eV (I.d 0) i) := by
  have ht : k * I.d 0 + i < I.d 0 * I.d 0 := by nlinarith
  unfold polysL
  rw [show 1 + 2 * I.d 0 + I.d 0 * I.d 0 + k * I.d 0 + i = ([(qF C I).2.1.getD (jF C I) []] ++
    ((List.range (I.d 0)).map fun i => gX C I I.x (eV (I.d 0) i, [])) ++
    ((List.range (I.d 0)).map fun i => gX C I I.y (eV (I.d 0) i, [])) ++
    ((List.range (I.d 0 * I.d 0)).map fun t =>
      gX C I I.x (eV (I.d 0) (t / I.d 0), eV (I.d 0) (t % I.d 0)))).length + (k * I.d 0 + i)
    by simp; ring, getD_append_right', getD_map_range _ _ _ ht]
  have h1 : (k * I.d 0 + i) / I.d 0 = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
  have h2 : (k * I.d 0 + i) % I.d 0 = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [h1, h2]

end Polys

/-! ### The triples of unit vectors -/

section Triples

variable {g : CallSt} [hp : Fact (pOf g).Prime]

theorem decVec_eV (i : ℕ) (hi : i < g.1.d 0) :
    decVec (decFp (pOf g)) (g.1.d 0) (eV (g.1.d 0) i) = eU ⟨i, hi⟩ :=
  GroupIso.GroupIsoSec.CohomAlg2.decVec_unitV _ _ hi

theorem trD_single (i : ℕ) (hi : i < g.1.d 0) :
    trD g (eV (g.1.d 0) i, []) = s1 (eU ⟨i, hi⟩) := by
  funext j
  fin_cases j
  · exact decVec_eV i hi
  · exact decVec_nil _ _
  · rfl

theorem trD_pair (k i : ℕ) (hk : k < g.1.d 0) (hi : i < g.1.d 0) :
    trD g (eV (g.1.d 0) k, eV (g.1.d 0) i) = s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩) := by
  funext j
  fin_cases j
  · exact decVec_eV k hk
  · exact decVec_eV i hi
  · rfl

end Triples

/-! ### The field `𝕂` and the embedding of `𝔽` -/

section Field

variable {R : TRoot} {C : ℕ} {g : CallSt} [hp : Fact (pOf g).Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}

theorem gX_cases (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) (hs : sameType C g.1 ≠ none) (X : FVec) (S : FVec × FVec) :
    ((FP (pOf g) (gX C g.1 X S)).Valid ∧ (FP (pOf g) (gX C g.1 X S)).deg ≤ g.1.d 1) ∨
      (FP (pOf g) (gX C g.1 X S)).deg = 0 := by
  obtain ⟨h1, -, h3⟩ := S_data (ρ := ρ) hT hC hρ hs X S
  by_cases hj : jX C g.1 X S < (qX C g.1 X S).1.length
  · obtain ⟨hv, hd, -⟩ := h1 hj
    exact Or.inl ⟨hv, hd⟩
  · right
    show (gX C g.1 X S).length - 1 = 0
    rw [h3 hj]; rfl

/-- **The field `𝕂` and its recorded roots** (`tensor:compatible-field-quotients`). -/
theorem kData_spec (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) (hs : sameType C g.1 ≠ none) :
    (FP (pOf g) (kData C g.1).1).Valid ∧
      ∀ t < (polysL C g.1).length, (FP (pOf g) ((polysL C g.1).getD t [])).Valid →
        evalR ((polysL C g.1).getD t []) ((FP (pOf g) (kData C g.1).1).dec (rootL C g.1 t)) = 0 := by
  have hb1 := GroupIso.W4Deep.pd_le_budget hT.tinv (i := 1) (by norm_num)
  have hb0 := GroupIso.W4Deep.pd_le_budget hT.tinv (i := 0) (by norm_num)
  have hpos0 := hT.pos 0 (by norm_num)
  have hb : pOf g ≤ g.1.budget := le_trans (Nat.le_self_pow (by omega) _) hb0
  have hcap : Nat.lcmUpto (g.1.d 1) ≤ capL g.1 := lcmUpto_le_budget hp.out hb1
  have hgs : ∀ g' ∈ polysL C g.1, ((FP (pOf g) g').Valid ∧ (FP (pOf g) g').deg ≤ g.1.d 1) ∨
      (FP (pOf g) g').deg = 0 := by
    intro g' hg'
    simp only [polysL, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hg'
    rcases hg' with (((rfl | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩) | ⟨t, -, rfl⟩) | ⟨t, -, rfl⟩
    · obtain ⟨-, hv, hd, -⟩ := F_data (ρ := ρ) hT hC hρ
      exact Or.inl ⟨hv, hd⟩
    all_goals exact gX_cases (ρ := ρ) hT hC hρ hs _ _
  obtain ⟨hv, -, hroot⟩ := kField_spec (p := pOf g) hb hcap (polysL C g.1) hgs
  exact ⟨hv, hroot⟩

/-- **The embedding `ε : 𝔽 → 𝕂`** at the recorded root of the field quotient of `𝔽`, with the
listed images of the basis `bF`. -/
theorem eps_spec (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) (hs : sameType C g.1 ≠ none) :
    ∃ ε : endD g ρ C →+* (FP (pOf g) (kData C g.1).1).K,
      ∀ l < (GroupIso.W17FMaps.bF C g.1).length, ∀ x : endD g ρ C,
        (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) =
          decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) ((GroupIso.W17FMaps.bF C g.1).getD l []) →
        ε x = (FP (pOf g) (kData C g.1).1).dec (epsE C g.1 l) := by
  obtain ⟨hKv, hroot⟩ := kData_spec (ρ := ρ) hT hC hρ hs
  obtain ⟨-, hv, -, f, hf⟩ := F_data (ρ := ρ) hT hC hρ
  have h0 : 0 < (polysL C g.1).length := by rw [polysL_length]; omega
  have hr := hroot 0 h0 (by rw [polysL_zero]; exact hv)
  rw [polysL_zero] at hr
  refine ⟨(tauY (F := FP (pOf g) ((qF C g.1).2.1.getD (jF C g.1) []))
    (algebraMap (ZMod (pOf g)) (FP (pOf g) (kData C g.1).1).K) _ hr).comp f, fun l hl x hx => ?_⟩
  rw [RingHom.comp_apply, hf l hl x hx, tauY_dec, epsE, kPres_eq, dec_evalE hKv]

end Field

/-! ### The greedy choice -/

section GreedySpec

variable {R : TRoot} {C : ℕ} {g : CallSt} [hp : Fact (pOf g).Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}

theorem greedy_succ (I : QTMTInst) (X : FVec) (o1 o2 m : ℕ) :
    (List.range (m + 1)).foldl (greedyStep C I X o1 o2) [] =
      greedyStep C I X o1 o2 ((List.range m).foldl (greedyStep C I X o1 o2) []) m := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_greedyFold (I : QTMTInst) (X : FVec) (o1 o2 m : ℕ) :
    ((List.range m).foldl (greedyStep C I X o1 o2) []).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [greedy_succ, greedyStep, List.length_append, ih, List.length_singleton]

/-- **The greedy values are those of a compatible system** (`tensor:compatible-field-quotients`): if every triple
passes the test of Step T2 for the tensor `X`, the greedy values `λ(eᵢ)` (singleton roots with
indices `o₁ + i`, pair roots with indices `o₂ + k d₀ + i`) are the values on the unit vectors of
an `F_p`-linear compatible field-value system over `ε`. -/
theorem greedy_spec (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) (hs : sameType C g.1 ≠ none) (X : FVec) (o1 o2 : ℕ)
    (hx1 : ∀ i < g.1.d 0, (polysL C g.1).getD (o1 + i) [] = gX C g.1 X (eV (g.1.d 0) i, []) ∧
      o1 + i < (polysL C g.1).length)
    (hx2 : ∀ k i, k < g.1.d 0 → i < g.1.d 0 →
      (polysL C g.1).getD (o2 + k * g.1.d 0 + i) [] = gX C g.1 X (eV (g.1.d 0) k, eV (g.1.d 0) i) ∧
        o2 + k * g.1.d 0 + i < (polysL C g.1).length)
    (hKv : (FP (pOf g) (kData C g.1).1).Valid) [Fact (Irreducible (FP (pOf g) (kData C g.1).1).toPoly)] [Finite (FP (pOf g) (kData C g.1).1).K]
    (hroot : ∀ t < (polysL C g.1).length, (FP (pOf g) ((polysL C g.1).getD t [])).Valid →
      evalR ((polysL C g.1).getD t []) ((FP (pOf g) (kData C g.1).1).dec (rootL C g.1 t)) = 0)
    (ε : endD g ρ C →+* (FP (pOf g) (kData C g.1).1).K)
    (hε : ∀ l < (GroupIso.W17FMaps.bF C g.1).length, ∀ x : endD g ρ C,
      (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) =
        decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) ((GroupIso.W17FMaps.bF C g.1).getD l []) →
      ε x = (FP (pOf g) (kData C g.1).1).dec (epsE C g.1 l))
    (hall : ∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
      ∃ (L : Type) (_ : Field L) (φ : bAlg (endD g ρ C) (opF C g X) S →+* L),
        fDeg g ρ C * (aDim g ρ C - rDef g ρ C) ≤
          finrank (ZMod (pOf g)) (annKer (bAlg (endD g ρ C) (opF C g X) S) φ)) :
    (greedy C g.1 X o1 o2).length = g.1.d 0 ∧
      ∃ lam : (Fin (g.1.d 0) → ZMod (pOf g)) → (FP (pOf g) (kData C g.1).1).K,
        (∀ u v, lam (u + v) = lam u + lam v) ∧ (∀ (a : ZMod (pOf g)) v, lam (a • v) = a • lam v) ∧
        GSys (K := (FP (pOf g) (kData C g.1).1).K) (endD g ρ C) (opF C g X) (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) ε lam ∧
        ∀ i : Fin (g.1.d 0), lam (eU i) = (FP (pOf g) (kData C g.1).1).dec ((greedy C g.1 X o1 o2).getD i []) := by
  classical
  obtain ⟨η, hη⟩ := Option.ne_none_iff_exists'.1 hs
  have hc2 := W17FMaps.two_c hT hC hρ
  have hFd := endD_isField hT hC hρ
  obtain ⟨hf, hfa⟩ := W17FMaps.fDeg_mul_aDim (W17FMaps.irredD_of_tIn hT hC hρ) (hT.pos 1 (by norm_num))
  have hcn : fDeg g ρ C * (aDim g ρ C - rDef g ρ C) ≤ g.1.d 1 := by
    rw [← hfa]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  -- the listed operators
  have hO : ∀ i (hi : i < g.1.d 0), decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1)
      (opX C g.1 X (eV (g.1.d 0) i)) = opF C g X (eU ⟨i, hi⟩) := fun i hi => by
    rw [decMat_opX hT hC hρ hη, decVec_eV i hi]
  -- the selected factors exist
  have hfound : ∀ S, (∃ j, trD g S j ≠ 0) → jX C g.1 X S < (qX C g.1 X S).1.length :=
    fun S hS => (S_data (ρ := ρ) hT hC hρ hs X S).2.1 (hall _ hS)
  have hvalid : ∀ S, (∃ j, trD g S j ≠ 0) → (FP (pOf g) (gX C g.1 X S)).Valid :=
    fun S hS => ((S_data (ρ := ρ) hT hC hρ hs X S).1 (hfound S hS)).1
  -- the tests for singletons and pairs
  have TS : ∀ i (hi : i < g.1.d 0),
      (∀ y ∈ candY C g.1 X (eV (g.1.d 0) i, []) (o1 + i),
        extOK C g.1 X (eV (g.1.d 0) i, []) y = true →
        ∃ ψ : bAlg (endD g ρ C) (opF C g X) (s1 (eU ⟨i, hi⟩)) →+* (FP (pOf g) (kData C g.1).1).K,
          Good (K := (FP (pOf g) (kData C g.1).1).K) (endD g ρ C) (opF C g X) (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) ε
            (s1 (eU ⟨i, hi⟩)) ψ ∧
          ψ ⟨opF C g X (eU ⟨i, hi⟩), op_mem_bAlg (s1 (eU ⟨i, hi⟩)) 0⟩ =
            (FP (pOf g) (kData C g.1).1).dec (valE C g.1 X (eV (g.1.d 0) i, []) y (opX C g.1 X (eV (g.1.d 0) i)))) ∧
      (∀ ψ : bAlg (endD g ρ C) (opF C g X) (s1 (eU ⟨i, hi⟩)) →+* (FP (pOf g) (kData C g.1).1).K,
        Good (K := (FP (pOf g) (kData C g.1).1).K) (endD g ρ C) (opF C g X) (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) ε
          (s1 (eU ⟨i, hi⟩)) ψ →
        ∃ y ∈ candY C g.1 X (eV (g.1.d 0) i, []) (o1 + i),
          extOK C g.1 X (eV (g.1.d 0) i, []) y = true ∧
          (FP (pOf g) (kData C g.1).1).dec (valE C g.1 X (eV (g.1.d 0) i, []) y (opX C g.1 X (eV (g.1.d 0) i))) =
            ψ ⟨opF C g X (eU ⟨i, hi⟩), op_mem_bAlg (s1 (eU ⟨i, hi⟩)) 0⟩) := by
    intro i hi
    have hS : ∃ j, trD g (eV (g.1.d 0) i, []) j ≠ 0 := by
      rw [trD_single i hi]; exact ⟨0, eU_ne_zero _⟩
    obtain ⟨h1, h2⟩ := (hx1 i hi)
    have hrt := hroot _ h2 (by rw [h1]; exact hvalid _ hS)
    rw [h1] at hrt
    have h := test_spec hT hC hρ hs X (eV (g.1.d 0) i, []) (o1 + i) hKv (hfound _ hS) hrt ε hε
    rw [trD_single i hi] at h
    obtain ⟨hsound, hcomp⟩ := h
    refine ⟨fun y hy hok => ?_, fun ψ hψ => ?_⟩
    · obtain ⟨ψ, hg, hv⟩ := hsound y hy hok
      exact ⟨ψ, hg, (hv _ _ (hO i hi).symm).symm⟩
    · obtain ⟨y, hy, hok, hv⟩ := hcomp ψ hψ
      exact ⟨y, hy, hok, hv _ _ (hO i hi).symm⟩
  have TP : ∀ k i (hk : k < g.1.d 0) (hi : i < g.1.d 0),
      (∀ y ∈ candY C g.1 X (eV (g.1.d 0) k, eV (g.1.d 0) i) (o2 + k * g.1.d 0 + i),
        extOK C g.1 X (eV (g.1.d 0) k, eV (g.1.d 0) i) y = true →
        ∃ ψ : bAlg (endD g ρ C) (opF C g X) (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) →+* (FP (pOf g) (kData C g.1).1).K,
          Good (K := (FP (pOf g) (kData C g.1).1).K) (endD g ρ C) (opF C g X) (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) ε
            (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) ψ ∧
          ψ ⟨opF C g X (eU ⟨k, hk⟩), op_mem_bAlg (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) 0⟩ =
            (FP (pOf g) (kData C g.1).1).dec (valE C g.1 X (eV (g.1.d 0) k, eV (g.1.d 0) i) y
              (opX C g.1 X (eV (g.1.d 0) k))) ∧
          ψ ⟨opF C g X (eU ⟨i, hi⟩), op_mem_bAlg (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) 1⟩ =
            (FP (pOf g) (kData C g.1).1).dec (valE C g.1 X (eV (g.1.d 0) k, eV (g.1.d 0) i) y
              (opX C g.1 X (eV (g.1.d 0) i)))) ∧
      (∀ ψ : bAlg (endD g ρ C) (opF C g X) (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) →+* (FP (pOf g) (kData C g.1).1).K,
        Good (K := (FP (pOf g) (kData C g.1).1).K) (endD g ρ C) (opF C g X) (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) ε
          (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) ψ →
        ∃ y ∈ candY C g.1 X (eV (g.1.d 0) k, eV (g.1.d 0) i) (o2 + k * g.1.d 0 + i),
          extOK C g.1 X (eV (g.1.d 0) k, eV (g.1.d 0) i) y = true ∧
          (FP (pOf g) (kData C g.1).1).dec (valE C g.1 X (eV (g.1.d 0) k, eV (g.1.d 0) i) y (opX C g.1 X (eV (g.1.d 0) k))) =
            ψ ⟨opF C g X (eU ⟨k, hk⟩), op_mem_bAlg (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) 0⟩ ∧
          (FP (pOf g) (kData C g.1).1).dec (valE C g.1 X (eV (g.1.d 0) k, eV (g.1.d 0) i) y (opX C g.1 X (eV (g.1.d 0) i))) =
            ψ ⟨opF C g X (eU ⟨i, hi⟩), op_mem_bAlg (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) 1⟩) := by
    intro k i hk hi
    have hS : ∃ j, trD g (eV (g.1.d 0) k, eV (g.1.d 0) i) j ≠ 0 := by
      rw [trD_pair k i hk hi]; exact ⟨0, eU_ne_zero _⟩
    obtain ⟨h1, h2⟩ := (hx2 k i hk hi)
    have hrt := hroot _ h2 (by rw [h1]; exact hvalid _ hS)
    rw [h1] at hrt
    have h := test_spec hT hC hρ hs X (eV (g.1.d 0) k, eV (g.1.d 0) i) (o2 + k * g.1.d 0 + i) hKv
      (hfound _ hS) hrt ε hε
    rw [trD_pair k i hk hi] at h
    obtain ⟨hsound, hcomp⟩ := h
    refine ⟨fun y hy hok => ?_, fun ψ hψ => ?_⟩
    · obtain ⟨ψ, hg, hv⟩ := hsound y hy hok
      exact ⟨ψ, hg, (hv _ _ (hO k hk).symm).symm, (hv _ _ (hO i hi).symm).symm⟩
    · obtain ⟨y, hy, hok, hv⟩ := hcomp ψ hψ
      exact ⟨y, hy, hok, hv _ _ (hO k hk).symm, hv _ _ (hO i hi).symm⟩
  -- the global system
  have hsing : ∀ i : Fin (g.1.d 0), ∃ χ : bAlg (endD g ρ C) (opF C g X) (s1 (Pi.single i 1)) →+* (FP (pOf g) (kData C g.1).1).K,
      fDeg g ρ C * (aDim g ρ C - rDef g ρ C) ≤
        finrank (ZMod (pOf g)) (annKer (bAlg (endD g ρ C) (opF C g X) (s1 (Pi.single i 1))) χ) := by
    intro i
    have hS : ∃ j, trD g (eV (g.1.d 0) i, []) j ≠ 0 := by
      rw [trD_single i.1 i.2]; exact ⟨0, eU_ne_zero _⟩
    have key : ∃ χ : bAlg (endD g ρ C) (opF C g X) (trD g (eV (g.1.d 0) i, [])) →+* (FP (pOf g) (kData C g.1).1).K,
        fDeg g ρ C * (aDim g ρ C - rDef g ρ C) ≤ finrank (ZMod (pOf g))
          (annKer (bAlg (endD g ρ C) (opF C g X) (trD g (eV (g.1.d 0) i, []))) χ) := by
      obtain ⟨hv, -, f, -, hc, -⟩ := (S_data (ρ := ρ) hT hC hρ hs X _).1 (hfound _ hS)
      have : Fact (Irreducible (FP (pOf g) (gX C g.1 X (eV (g.1.d 0) i, []))).toPoly) :=
        ⟨hv.irreducible⟩
      obtain ⟨h1, h2⟩ := hx1 i.1 i.2
      have hrt := hroot _ h2 (by rw [h1]; exact hv)
      rw [h1] at hrt
      refine ⟨(tauY (F := FP (pOf g) (gX C g.1 X (eV (g.1.d 0) i, [])))
        (algebraMap (ZMod (pOf g)) (FP (pOf g) (kData C g.1).1).K) _ hrt).comp f, ?_⟩
      rw [annKer_comp_inj f _ (RingHom.injective _)]
      exact hc
    rw [trD_single i.1 i.2] at key
    exact key
  obtain ⟨lam1, hadd1, hsm1, hsys1⟩ := exists_sys_field hc2 hcn hFd (opF_add C g X)
    (opF_smul C g X) hall ε hsing
  have hG1 : GSys (K := (FP (pOf g) (kData C g.1).1).K) (endD g ρ C) (opF C g X) (fDeg g ρ C * (aDim g ρ C - rDef g ρ C))
      ε lam1 := fun S hS => by
    obtain ⟨ψ, h1, h2, h3⟩ := hsys1 S hS
    exact ⟨ψ, ⟨h1, h3⟩, h2⟩
  -- the invariant of the greedy fold
  have hinv : ∀ m ≤ g.1.d 0,
      (∀ z ∈ (List.range m).foldl (greedyStep C g.1 X o1 o2) [], rd (FP (pOf g) (kData C g.1).1) z = z) ∧
      (∀ i : Fin (g.1.d 0), (i : ℕ) < m →
        ∃ ψ : bAlg (endD g ρ C) (opF C g X) (s1 (eU i)) →+* (FP (pOf g) (kData C g.1).1).K,
          Good (K := (FP (pOf g) (kData C g.1).1).K) (endD g ρ C) (opF C g X) (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) ε
            _ ψ ∧
          ψ ⟨opF C g X (eU i), op_mem_bAlg (O := opF C g X) (s1 (eU i)) 0⟩ =
            (FP (pOf g) (kData C g.1).1).dec (((List.range m).foldl (greedyStep C g.1 X o1 o2) []).getD i [])) ∧
      (∀ k i : Fin (g.1.d 0), (k : ℕ) < i → (i : ℕ) < m →
        ∃ ψ : bAlg (endD g ρ C) (opF C g X) (s2 (eU k) (eU i)) →+* (FP (pOf g) (kData C g.1).1).K,
          Good (K := (FP (pOf g) (kData C g.1).1).K) (endD g ρ C) (opF C g X) (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) ε
            _ ψ ∧
          ψ ⟨opF C g X (eU k), op_mem_bAlg (O := opF C g X) (s2 (eU k) (eU i)) 0⟩ =
            (FP (pOf g) (kData C g.1).1).dec (((List.range m).foldl (greedyStep C g.1 X o1 o2) []).getD k []) ∧
          ψ ⟨opF C g X (eU i), op_mem_bAlg (O := opF C g X) (s2 (eU k) (eU i)) 1⟩ =
            (FP (pOf g) (kData C g.1).1).dec (((List.range m).foldl (greedyStep C g.1 X o1 o2) []).getD i [])) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨by simp, fun i h => absurd h (Nat.not_lt_zero _),
        fun k i _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨hnorm, hs1, hs2⟩ := ih (by omega)
      have hmm : m < g.1.d 0 := by omega
      have hlen := length_greedyFold (C := C) g.1 X o1 o2 m
      obtain ⟨t, hxs, hfix⟩ := greedy_crt hc2 hG1
        (fun i => (FP (pOf g) (kData C g.1).1).dec (((List.range m).foldl (greedyStep C g.1 X o1 o2) []).getD i [])) m hs1 hs2
      have htw := sys_twist hG1 t hfix
      obtain ⟨ψs, hgs, hvs⟩ := htw (s1 (eU ⟨m, hmm⟩)) ⟨0, eU_ne_zero _⟩
      obtain ⟨y, hy, hok, hyv⟩ := (TS m hmm).2 ψs hgs
      have hnormE : ∀ (S : FVec × FVec) (y : FElt) (M : FMat), rd (FP (pOf g) (kData C g.1).1) (valE C g.1 X S y M) =
          valE C g.1 X S y M := fun S y M => by
        rw [valE, kPres_eq]; exact rd_evalE hKv _ _
      have hx'cand : valE C g.1 X (eV (g.1.d 0) m, []) y (opX C g.1 X (eV (g.1.d 0) m)) ∈
          candX C g.1 X m (o1 + m) :=
        List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, hok⟩, rfl⟩
      have hx'val : (FP (pOf g) (kData C g.1).1).dec (valE C g.1 X (eV (g.1.d 0) m, []) y (opX C g.1 X (eV (g.1.d 0) m))) =
          (W17FMaps.frobK (p := pOf g) (FP (pOf g) (kData C g.1).1).K ^ t) (lam1 (eU ⟨m, hmm⟩)) :=
        hyv.trans (hvs _ 0 rfl)
      have hmemF : ∀ k < m, ((List.range m).foldl (greedyStep C g.1 X o1 o2) []).getD k [] ∈
          (List.range m).foldl (greedyStep C g.1 X o1 o2) [] := fun k hk => by
        rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]; exact List.getElem_mem _
      have hpass : ∀ k < m, pairOK C g.1 X k m (o2 + k * g.1.d 0 + m)
          (((List.range m).foldl (greedyStep C g.1 X o1 o2) []).getD k [])
          (valE C g.1 X (eV (g.1.d 0) m, []) y (opX C g.1 X (eV (g.1.d 0) m))) = true := by
        intro k hk
        obtain ⟨ψp, hgp, hvp⟩ := htw (s2 (eU ⟨k, by omega⟩) (eU ⟨m, hmm⟩)) ⟨0, eU_ne_zero _⟩
        obtain ⟨y', hy', hok', hv0, hv1⟩ := (TP k m (by omega) hmm).2 ψp hgp
        rw [pairOK, List.any_eq_true]
        refine ⟨y', hy', ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq]
        refine ⟨⟨hok', ?_⟩, ?_⟩
        · refine eq_of_dec_eq hKv (hnormE _ _ _) (hnorm _ (hmemF k hk)) ?_
          exact (hv0.trans (hvp _ 0 rfl)).trans (hxs ⟨k, by omega⟩ hk).symm
        · refine eq_of_dec_eq hKv (hnormE _ _ _) (hnormE _ _ _) ?_
          exact (hv1.trans (hvp _ 1 rfl)).trans hx'val.symm
      -- the pick
      have hL : valE C g.1 X (eV (g.1.d 0) m, []) y (opX C g.1 X (eV (g.1.d 0) m)) ∈
          (candX C g.1 X m (o1 + m)).filter (fun x => (List.range m).all fun k =>
            pairOK C g.1 X k m (o2 + k * g.1.d 0 + m)
              (((List.range m).foldl (greedyStep C g.1 X o1 o2) []).getD k []) x) :=
        List.mem_filter.2 ⟨hx'cand, by
          rw [List.all_eq_true]; intro k hk; exact hpass k (List.mem_range.1 hk)⟩
      have hpick : ((candX C g.1 X m (o1 + m)).filter (fun x => (List.range m).all fun k =>
            pairOK C g.1 X k m (o2 + k * g.1.d 0 + m)
              (((List.range m).foldl (greedyStep C g.1 X o1 o2) []).getD k []) x)).headD [] ∈
          (candX C g.1 X m (o1 + m)).filter (fun x => (List.range m).all fun k =>
            pairOK C g.1 X k m (o2 + k * g.1.d 0 + m)
              (((List.range m).foldl (greedyStep C g.1 X o1 o2) []).getD k []) x) := by
        revert hL
        cases ((candX C g.1 X m (o1 + m)).filter (fun x => (List.range m).all fun k =>
            pairOK C g.1 X k m (o2 + k * g.1.d 0 + m)
              (((List.range m).foldl (greedyStep C g.1 X o1 o2) []).getD k []) x)) with
        | nil => intro h; simp at h
        | cons a l => intro _; exact List.mem_cons_self
      obtain ⟨hpc, hpp⟩ := List.mem_filter.1 hpick
      rw [List.all_eq_true] at hpp
      obtain ⟨y0, hy0f, hy0e⟩ := List.mem_map.1 hpc
      obtain ⟨hy0, hok0⟩ := List.mem_filter.1 hy0f
      rw [greedy_succ, greedyStep]
      refine ⟨fun z hz => ?_, fun i hi => ?_, fun k i hki hi => ?_⟩
      · rcases List.mem_append.1 hz with hz | hz
        · exact hnorm z hz
        · rw [List.mem_singleton] at hz
          rw [hz, ← hy0e]
          exact hnormE _ _ _
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · obtain ⟨ψ, hg, hv⟩ := hs1 i hi
          refine ⟨ψ, hg, ?_⟩
          rw [hv, List.getD_append _ _ _ _ (by rw [hlen]; exact hi)]
        · have hie : i = ⟨m, hmm⟩ := Fin.ext hi
          subst hie
          obtain ⟨ψ, hg, hv⟩ := (TS m hmm).1 y0 hy0 hok0
          refine ⟨ψ, hg, ?_⟩
          rw [hv, hy0e, List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self]
          rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · obtain ⟨ψ, hg, hv0, hv1⟩ := hs2 k i hki hi
          refine ⟨ψ, hg, ?_, ?_⟩
          · rw [hv0, List.getD_append _ _ _ _ (by rw [hlen]; omega)]
          · rw [hv1, List.getD_append _ _ _ _ (by rw [hlen]; exact hi)]
        · have hie : i = ⟨m, hmm⟩ := Fin.ext hi
          subst hie
          have hk : (k : ℕ) < m := hki
          have hpk := hpp k (List.mem_range.2 hk)
          rw [pairOK, List.any_eq_true] at hpk
          obtain ⟨y', hy', hpk⟩ := hpk
          simp only [Bool.and_eq_true, beq_iff_eq] at hpk
          obtain ⟨⟨hok', he0⟩, he1⟩ := hpk
          obtain ⟨ψ, hg, hv0, hv1⟩ := (TP k m k.2 hmm).1 y' hy' hok'
          refine ⟨ψ, hg, ?_, ?_⟩
          · rw [hv0, he0, List.getD_append _ _ _ _ (by rw [hlen]; exact hk)]
          · rw [hv1, he1, List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self]
            rfl
  obtain ⟨-, hs1, hs2⟩ := hinv (g.1.d 0) le_rfl
  obtain ⟨t, hxs, hfix⟩ := greedy_crt hc2 hG1
    (fun i => (FP (pOf g) (kData C g.1).1).dec (((List.range (g.1.d 0)).foldl (greedyStep C g.1 X o1 o2) []).getD i []))
    (g.1.d 0) hs1 hs2
  refine ⟨length_greedyFold g.1 X o1 o2 _, fun v => (W17FMaps.frobK (p := pOf g) (FP (pOf g) (kData C g.1).1).K ^ t) (lam1 v),
    fun u v => by dsimp only; rw [hadd1, map_add], fun a v => by dsimp only; rw [hsm1, map_smul],
    sys_twist hG1 t hfix, fun i => (hxs i i.2).symm⟩

end GreedySpec

/-! ### Correctness of the algorithm -/

section Final

variable {R : TRoot} {C : ℕ} {g : CallSt} [hp : Fact (pOf g).Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}

/-- An additive, `F_p`-homogeneous map on `A₁` is determined by its values on the unit vectors. -/
theorem lin_eq_sum {M : Type*} [AddCommGroup M] [Module (ZMod (pOf g)) M]
    (lam : (Fin (g.1.d 0) → ZMod (pOf g)) → M) (hadd : ∀ u v, lam (u + v) = lam u + lam v)
    (hsm : ∀ (a : ZMod (pOf g)) v, lam (a • v) = a • lam v) (v : Fin (g.1.d 0) → ZMod (pOf g)) :
    lam v = ∑ i, v i • lam (eU i) := by
  let lamA : (Fin (g.1.d 0) → ZMod (pOf g)) →+ M := AddMonoidHom.mk' lam hadd
  have hv : v = ∑ i, v i • (eU i : Fin (g.1.d 0) → ZMod (pOf g)) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  conv_lhs => rw [hv]
  rw [show lam (∑ i, v i • (eU i : Fin (g.1.d 0) → ZMod (pOf g))) =
    lamA (∑ i, v i • (eU i : Fin (g.1.d 0) → ZMod (pOf g))) from rfl, map_sum]
  exact Finset.sum_congr rfl fun i _ => hsm _ _

/-- **Correctness of `fsAlg`** (`tensor:putting-field-values-one-field`, `tensor:T3-proof`): the data required by
`W17FMaps.field_sys_alg`. -/
theorem fsAlg_spec (hC : GroupIso.W9Deep.lcC1 ≤ C) (hT : TIn R C g) (hs : sameType C g.1 ≠ none)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) :
    ∃ (K : Subalgebra (ZMod (pOf g)) (Matrix (Fin (fsAlg C g).1) (Fin (fsAlg C g).1) (ZMod (pOf g))))
      (_ : IsField K) (ε : endD g ρ C →+* K),
      (∀ (x : endD g ρ C) (i : ℕ), i < (GroupIso.W17FMaps.bF C g.1).length →
        (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) =
          decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) ((GroupIso.W17FMaps.bF C g.1).getD i []) →
        (ε x : Matrix (Fin (fsAlg C g).1) (Fin (fsAlg C g).1) (ZMod (pOf g))) =
          decMat (decFp (pOf g)) (fsAlg C g).1 (fsAlg C g).1 ((fsAlg C g).2.1.getD i [])) ∧
      ((∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
          Passes g ρ C (pairN C g) (dT g) S) →
        CompSys (endD g ρ C) (fun v => opO (pairN C g) (GroupIso.W11DeepT.contr g.1.d v (dT g)))
          (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) K ε
          (GroupIso.W16T3b.lamM (pOf g) (fsAlg C g).1 (g.1.d 0) (fsAlg C g).2.2.1)) ∧
      ((∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
          Passes g ρ C (pairN C g) (dT' g) S) →
        CompSys (endD g ρ C) (fun v => opO (pairN C g) (GroupIso.W11DeepT.contr g.1.d v (dT' g)))
          (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) K ε
          (GroupIso.W16T3b.lamM (pOf g) (fsAlg C g).1 (g.1.d 0) (fsAlg C g).2.2.2)) := by
  obtain ⟨hKv, hroot⟩ := kData_spec (ρ := ρ) hT hC hρ hs
  have : Fact (Irreducible (FP (pOf g) (kData C g.1).1).toPoly) := ⟨hKv.irreducible⟩
  have := finite_K _ hKv
  obtain ⟨ε', hε'⟩ := eps_spec (ρ := ρ) hT hC hρ hs
  have hinj : Function.Injective (regM hKv) := Algebra.leftMulMatrix_injective _
  let e := AlgEquiv.ofInjective (regM hKv) hinj
  have he : ∀ z, ((e z : (regM hKv).range) : Matrix (Fin (FP (pOf g) (kData C g.1).1).deg) (Fin (FP (pOf g) (kData C g.1).1).deg) (ZMod (pOf g))) =
      regM hKv z := fun z => AlgEquiv.ofInjective_apply _ hinj z
  have hfield : IsField (regM hKv).range :=
    MulEquiv.isField (Field.toIsField (FP (pOf g) (kData C g.1).1).K) e.symm.toMulEquiv
  -- the systems of the two tensors
  have hsysX : ∀ (X : FVec) (o1 o2 : ℕ) (lT : List FMat),
      (∀ i < g.1.d 0, (polysL C g.1).getD (o1 + i) [] = gX C g.1 X (eV (g.1.d 0) i, []) ∧
        o1 + i < (polysL C g.1).length) →
      (∀ k i, k < g.1.d 0 → i < g.1.d 0 →
        (polysL C g.1).getD (o2 + k * g.1.d 0 + i) [] = gX C g.1 X (eV (g.1.d 0) k, eV (g.1.d 0) i) ∧
          o2 + k * g.1.d 0 + i < (polysL C g.1).length) →
      lT = (greedy C g.1 X o1 o2).map (regL (kPres C g.1)) →
      (∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
        ∃ (L : Type) (_ : Field L) (φ : bAlg (endD g ρ C) (opF C g X) S →+* L),
          fDeg g ρ C * (aDim g ρ C - rDef g ρ C) ≤
            finrank (ZMod (pOf g)) (annKer (bAlg (endD g ρ C) (opF C g X) S) φ)) →
      CompSys (endD g ρ C) (opF C g X) (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) (regM hKv).range
        (e.toRingEquiv.toRingHom.comp ε') (GroupIso.W16T3b.lamM (pOf g) (FP (pOf g) (kData C g.1).1).deg (g.1.d 0) lT) := by
    intro X o1 o2 lT hx1 hx2 hlT hall
    obtain ⟨hlen, lam, hadd, hsm, hG, hval⟩ :=
      greedy_spec hT hC hρ hs X o1 o2 hx1 hx2 hKv hroot ε' hε' hall
    have hlam : ∀ v, GroupIso.W16T3b.lamM (pOf g) (FP (pOf g) (kData C g.1).1).deg (g.1.d 0) lT v = regM hKv (lam v) := by
      intro v
      rw [lin_eq_sum lam hadd hsm v, map_sum, GroupIso.W16T3b.lamM]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hval i, hlT, List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact i.2),
        List.getElem_map, kPres_eq, decMat_regL hKv,
        ← List.getD_eq_getElem _ [] (by rw [hlen]; exact i.2)]
    intro S hS
    obtain ⟨ψ, ⟨hF, hA⟩, hO⟩ := hG S hS
    refine ⟨e.toRingEquiv.toRingHom.comp ψ, fun x hx => ?_, fun x i hx => ?_, ?_⟩
    · show e (ψ x) = e (ε' ⟨x, hx⟩)
      rw [hF x hx]
    · show (e (ψ x)).1 = _
      rw [he, hO x i hx, hlam]
    · rw [annKer_comp_inj ψ e.toRingEquiv.toRingHom e.toRingEquiv.injective]; exact hA
  refine ⟨(regM hKv).range, hfield, e.toRingEquiv.toRingHom.comp ε', fun x i hi hx => ?_, ?_, ?_⟩
  · show (e (ε' x)).1 = _
    rw [he, hε' i hi x hx]
    show _ = decMat (decFp (pOf g)) (FP (pOf g) (kData C g.1).1).deg (FP (pOf g) (kData C g.1).1).deg
      (((List.range (GroupIso.W17FMaps.bF C g.1).length).map
        (fun i => regL (kPres C g.1) (epsE C g.1 i))).getD i [])
    rw [getD_map_range _ _ _ hi, kPres_eq, decMat_regL hKv]
  · intro hall
    exact hsysX g.1.x 1 (1 + 2 * g.1.d 0) _
      (fun i hi => ⟨polysL_x1 C g.1 i hi, by rw [polysL_length]; omega⟩)
      (fun k i hk hi => ⟨polysL_x2 C g.1 k i hk hi, by rw [polysL_length]; nlinarith⟩) rfl hall
  · intro hall
    exact hsysX g.1.y (1 + g.1.d 0) (1 + 2 * g.1.d 0 + g.1.d 0 * g.1.d 0) _
      (fun i hi => ⟨polysL_y1 C g.1 i hi, by rw [polysL_length]; omega⟩)
      (fun k i hk hi => ⟨polysL_y2 C g.1 k i hk hi, by rw [polysL_length]; nlinarith⟩) rfl hall

end Final

end GroupIso.W18FMaps
