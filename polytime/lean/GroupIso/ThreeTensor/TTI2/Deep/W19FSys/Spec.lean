import GroupIso.ThreeTensor.TTI2.Deep.W19FSys.Data
import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Main

/-!
# Compatible field-value systems from listed operators: correctness

`fsGen_spec`: under the hypotheses `FdHyp` (scalar field) and `OpHyp` (the listed operators of the
two tensors), the output of `fsGen` is a field `𝕂 ≤ Mat_L(F_p)` (the regular representation of the
presented field), the images of the listed basis of `𝔽` under an embedding `ε : 𝔽 → 𝕂`, and, for
each tensor all of whose triples of marks with a nonzero entry have a field quotient with an
annihilator of dimension at least `need`, the values `λ(eᵢ)` of a compatible field-value system
(`tensor:compatible-field-quotients`, `tensor:putting-field-values-one-field`). This is `W18FMaps.fsAlg_spec` with
the same proof, for operators given by lists.

Not a numbered environment; all proved.
-/

namespace GroupIso.W19FSys

open Matrix Module
open GroupIso.W14T23 (annKer)
open GroupIso.W15T23 (entL)
open GroupIso.W17FMaps (bAlg fd_le_bAlg op_mem_bAlg s1 s2 CompSys)
open GroupIso.W18FMaps (FP evalR tauY tauY_dec dec_evalE kField_spec lcmUpto_le_budget eU eU_ne_zero
  Good GSys greedy_crt sys_twist exists_sys_field eq_of_dec_eq rd_evalE annKer_comp_inj finite_K
  regM regL decMat_regL getD_append_left' getD_append_right')
open GroupIso.MTC.Alg (rd)
open GroupIso.FqLA (getD_map_range)

/-! ### The listed fields -/

section Polys

variable (P : FSIn)

theorem gpolys_length : (gpolys P).length = 1 + 2 * P.d0 + 2 * (P.d0 * P.d0) := by
  simp only [gpolys, List.length_append, List.length_singleton, List.length_map, List.length_range]
  ring

theorem gpolys_zero : (gpolys P).getD 0 [] = (gqF P).2.1.getD (gjF P) [] := by
  simp [gpolys]

theorem gpolys_x1 (i : ℕ) (hi : i < P.d0) :
    (gpolys P).getD (1 + i) [] = ggX P (P.ox.getD i [], []) := by
  unfold gpolys
  rw [getD_append_left' _ _ _ (by simp; omega), getD_append_left' _ _ _ (by simp; omega),
    getD_append_left' _ _ _ (by simp; omega)]
  rw [show 1 + i = ([(gqF P).2.1.getD (gjF P) []]).length + i by simp, getD_append_right',
    getD_map_range _ _ _ hi]

theorem gpolys_y1 (i : ℕ) (hi : i < P.d0) :
    (gpolys P).getD (1 + P.d0 + i) [] = ggX P (P.oy.getD i [], []) := by
  unfold gpolys
  rw [getD_append_left' _ _ _ (by simp; omega), getD_append_left' _ _ _ (by simp; omega)]
  rw [show 1 + P.d0 + i = ([(gqF P).2.1.getD (gjF P) []] ++
    (List.range P.d0).map fun i => ggX P (P.ox.getD i [], [])).length + i by simp; ring,
    getD_append_right', getD_map_range _ _ _ hi]

theorem gpolys_x2 (k i : ℕ) (hk : k < P.d0) (hi : i < P.d0) :
    (gpolys P).getD (1 + 2 * P.d0 + k * P.d0 + i) [] =
      ggX P (P.ox.getD k [], P.ox.getD i []) := by
  have ht : k * P.d0 + i < P.d0 * P.d0 := by nlinarith
  unfold gpolys
  rw [getD_append_left' _ _ _ (by simp; omega)]
  rw [show 1 + 2 * P.d0 + k * P.d0 + i = ([(gqF P).2.1.getD (gjF P) []] ++
    ((List.range P.d0).map fun i => ggX P (P.ox.getD i [], [])) ++
    ((List.range P.d0).map fun i => ggX P (P.oy.getD i [], []))).length + (k * P.d0 + i)
    by simp; ring, getD_append_right', getD_map_range _ _ _ ht]
  have h1 : (k * P.d0 + i) / P.d0 = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
  have h2 : (k * P.d0 + i) % P.d0 = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [h1, h2]

theorem gpolys_y2 (k i : ℕ) (hk : k < P.d0) (hi : i < P.d0) :
    (gpolys P).getD (1 + 2 * P.d0 + P.d0 * P.d0 + k * P.d0 + i) [] =
      ggX P (P.oy.getD k [], P.oy.getD i []) := by
  have ht : k * P.d0 + i < P.d0 * P.d0 := by nlinarith
  unfold gpolys
  rw [show 1 + 2 * P.d0 + P.d0 * P.d0 + k * P.d0 + i = ([(gqF P).2.1.getD (gjF P) []] ++
    ((List.range P.d0).map fun i => ggX P (P.ox.getD i [], [])) ++
    ((List.range P.d0).map fun i => ggX P (P.oy.getD i [], [])) ++
    ((List.range (P.d0 * P.d0)).map fun t =>
      ggX P (P.ox.getD (t / P.d0) [], P.ox.getD (t % P.d0) []))).length + (k * P.d0 + i)
    by simp; ring, getD_append_right', getD_map_range _ _ _ ht]
  have h1 : (k * P.d0 + i) / P.d0 = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
  have h2 : (k * P.d0 + i) % P.d0 = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [h1, h2]

end Polys

/-! ### The triples of unit vectors -/

section Triples

variable {P : FSIn} [hp : Fact P.p.Prime] {os : List FMat}
  {O : (Fin P.d0 → ZMod P.p) → Matrix (Fin P.n) (Fin P.n) (ZMod P.p)}

theorem sing_h0 (hO : OpHyp P os O) (i : ℕ) (hi : i < P.d0) :
    decMat (decFp P.p) P.n P.n (os.getD i [], ([] : FMat)).1 = O (s1 (eU ⟨i, hi⟩) 0) :=
  hO.dec i hi

theorem sing_h1 (hO : OpHyp P os O) (i : ℕ) (hi : i < P.d0) :
    decMat (decFp P.p) P.n P.n (os.getD i [], ([] : FMat)).2 = O (s1 (eU ⟨i, hi⟩) 1) := by
  show _ = O 0
  rw [dec_nil, hO.zero]

theorem pair_h0 (hO : OpHyp P os O) (k i : ℕ) (hk : k < P.d0) (hi : i < P.d0) :
    decMat (decFp P.p) P.n P.n (os.getD k [], os.getD i []).1 =
      O (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩) 0) :=
  hO.dec k hk

theorem pair_h1 (hO : OpHyp P os O) (k i : ℕ) (hk : k < P.d0) (hi : i < P.d0) :
    decMat (decFp P.p) P.n P.n (os.getD k [], os.getD i []).2 =
      O (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩) 1) :=
  hO.dec i hi

end Triples

/-! ### The field `𝕂` and the embedding of `𝔽` -/

section Field

variable {P : FSIn} [hp : Fact P.p.Prime]
  {Fd : Subalgebra (ZMod P.p) (Matrix (Fin P.n) (Fin P.n) (ZMod P.p))}
  {Ox Oy : (Fin P.d0 → ZMod P.p) → Matrix (Fin P.n) (Fin P.n) (ZMod P.p)}

theorem ggX_cases_of (hH : FdHyp P Fd) {O : (Fin P.d0 → ZMod P.p) → Matrix (Fin P.n) (Fin P.n) (ZMod P.p)}
    (hO0 : O 0 = 0) (S : FMat × FMat) (T : Fin 3 → Fin P.d0 → ZMod P.p)
    (h0 : decMat (decFp P.p) P.n P.n S.1 = O (T 0)) (h1 : decMat (decFp P.p) P.n P.n S.2 = O (T 1))
    (h2 : T 2 = 0) :
    ((FP P.p (ggX P S)).Valid ∧ (FP P.p (ggX P S)).deg ≤ P.n) ∨ (FP P.p (ggX P S)).deg = 0 := by
  obtain ⟨d1, -, d3⟩ := gS_data (Fd := Fd) hH hO0 S T h0 h1 h2
  by_cases hj : gjX P S < (gqX P S).1.length
  · obtain ⟨hv, hd, -⟩ := d1 hj
    exact Or.inl ⟨hv, hd⟩
  · right
    show (ggX P S).length - 1 = 0
    rw [d3 hj]; rfl

/-- **The field `𝕂` and its recorded roots** (`tensor:compatible-field-quotients`). -/
theorem gkData_spec (hH : FdHyp P Fd) (hOx : OpHyp P P.ox Ox) (hOy : OpHyp P P.oy Oy) :
    (FP P.p (gkData P).1).Valid ∧
      ∀ t < (gpolys P).length, (FP P.p ((gpolys P).getD t [])).Valid →
        evalR ((gpolys P).getD t []) ((FP P.p (gkData P).1).dec (grootL P t)) = 0 := by
  have hb : P.p ≤ P.budget := le_trans (Nat.le_self_pow (by have := hH.pos; omega) _) hH.budget
  have hcap : Nat.lcmUpto P.n ≤ gcap P := lcmUpto_le_budget hp.out hH.budget
  have hs : ∀ (os : List FMat) (O : (Fin P.d0 → ZMod P.p) → Matrix (Fin P.n) (Fin P.n) (ZMod P.p)),
      OpHyp P os O → ∀ i < P.d0, ((FP P.p (ggX P (os.getD i [], []))).Valid ∧
        (FP P.p (ggX P (os.getD i [], []))).deg ≤ P.n) ∨ (FP P.p (ggX P (os.getD i [], []))).deg = 0 :=
    fun os O hO i hi => ggX_cases_of hH hO.zero _ (s1 (eU ⟨i, hi⟩)) (sing_h0 hO i hi)
      (sing_h1 hO i hi) rfl
  have hpr : ∀ (os : List FMat) (O : (Fin P.d0 → ZMod P.p) → Matrix (Fin P.n) (Fin P.n) (ZMod P.p)),
      OpHyp P os O → ∀ t < P.d0 * P.d0,
        ((FP P.p (ggX P (os.getD (t / P.d0) [], os.getD (t % P.d0) []))).Valid ∧
        (FP P.p (ggX P (os.getD (t / P.d0) [], os.getD (t % P.d0) []))).deg ≤ P.n) ∨
          (FP P.p (ggX P (os.getD (t / P.d0) [], os.getD (t % P.d0) []))).deg = 0 := by
    intro os O hO t ht
    have hd : 0 < P.d0 := Nat.pos_of_ne_zero fun h => by rw [h] at ht; simp at ht
    have h1 : t / P.d0 < P.d0 := Nat.div_lt_of_lt_mul ht
    have h2 : t % P.d0 < P.d0 := Nat.mod_lt _ hd
    exact ggX_cases_of hH hO.zero _ (s2 (eU ⟨_, h1⟩) (eU ⟨_, h2⟩)) (pair_h0 hO _ _ h1 h2)
      (pair_h1 hO _ _ h1 h2) rfl
  have hgs : ∀ g' ∈ gpolys P, ((FP P.p g').Valid ∧ (FP P.p g').deg ≤ P.n) ∨
      (FP P.p g').deg = 0 := by
    intro g' hg'
    simp only [gpolys, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hg'
    rcases hg' with (((rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · obtain ⟨-, hv, hd, -⟩ := gF_data hH
      exact Or.inl ⟨hv, hd⟩
    · exact hs _ _ hOx i hi
    · exact hs _ _ hOy i hi
    · exact hpr _ _ hOx t ht
    · exact hpr _ _ hOy t ht
  obtain ⟨hv, -, hroot⟩ := kField_spec (p := P.p) hb hcap (gpolys P) hgs
  exact ⟨hv, hroot⟩

/-- **The embedding `ε : 𝔽 → 𝕂`** at the recorded root of the field quotient of `𝔽`, with the
listed images of the basis. -/
theorem geps_spec (hH : FdHyp P Fd) (hOx : OpHyp P P.ox Ox) (hOy : OpHyp P P.oy Oy) :
    ∃ ε : Fd →+* (FP P.p (gkData P).1).K,
      ∀ l < P.bF.length, ∀ x : Fd,
        (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) =
          decMat (decFp P.p) P.n P.n (P.bF.getD l []) →
        ε x = (FP P.p (gkData P).1).dec (gepsE P l) := by
  obtain ⟨hKv, hroot⟩ := gkData_spec hH hOx hOy
  obtain ⟨-, hv, -, f, hf⟩ := gF_data hH
  have h0 : 0 < (gpolys P).length := by rw [gpolys_length]; omega
  have hr := hroot 0 h0 (by rw [gpolys_zero]; exact hv)
  rw [gpolys_zero] at hr
  refine ⟨(tauY (F := FP P.p ((gqF P).2.1.getD (gjF P) []))
    (algebraMap (ZMod P.p) (FP P.p (gkData P).1).K) _ hr).comp f, fun l hl x hx => ?_⟩
  rw [RingHom.comp_apply, hf l hl x hx, tauY_dec, gepsE, gkPres_eq, dec_evalE hKv]

end Field

/-! ### The greedy choice -/

section GreedySpec

variable {P : FSIn} [hp : Fact P.p.Prime]
  {Fd : Subalgebra (ZMod P.p) (Matrix (Fin P.n) (Fin P.n) (ZMod P.p))}

theorem ggreedy_succ (P : FSIn) (os : List FMat) (o1 o2 m : ℕ) :
    (List.range (m + 1)).foldl (gstep P os o1 o2) [] =
      gstep P os o1 o2 ((List.range m).foldl (gstep P os o1 o2) []) m := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_ggreedyFold (P : FSIn) (os : List FMat) (o1 o2 m : ℕ) :
    ((List.range m).foldl (gstep P os o1 o2) []).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ggreedy_succ, gstep, List.length_append, ih, List.length_singleton]

/-- **The greedy values are those of a compatible system** (`tensor:compatible-field-quotients`): if every triple
of marks with a nonzero entry has a field quotient whose kernel annihilates at least `need`
dimensions, the greedy values `λ(eᵢ)` (singleton roots with indices `o₁ + i`, pair roots with
indices `o₂ + k d₀ + i`) are the values on the unit vectors of an `F_p`-linear compatible
field-value system over `ε`. -/
theorem ggreedy_spec (hH : FdHyp P Fd) {os : List FMat}
    {O : (Fin P.d0 → ZMod P.p) → Matrix (Fin P.n) (Fin P.n) (ZMod P.p)} (hO : OpHyp P os O)
    (o1 o2 : ℕ)
    (hx1 : ∀ i < P.d0, (gpolys P).getD (o1 + i) [] = ggX P (os.getD i [], []) ∧
      o1 + i < (gpolys P).length)
    (hx2 : ∀ k i, k < P.d0 → i < P.d0 →
      (gpolys P).getD (o2 + k * P.d0 + i) [] = ggX P (os.getD k [], os.getD i []) ∧
        o2 + k * P.d0 + i < (gpolys P).length)
    (hKv : (FP P.p (gkData P).1).Valid) [Fact (Irreducible (FP P.p (gkData P).1).toPoly)]
    [Finite (FP P.p (gkData P).1).K]
    (hroot : ∀ t < (gpolys P).length, (FP P.p ((gpolys P).getD t [])).Valid →
      evalR ((gpolys P).getD t []) ((FP P.p (gkData P).1).dec (grootL P t)) = 0)
    (ε : Fd →+* (FP P.p (gkData P).1).K)
    (hε : ∀ l < P.bF.length, ∀ x : Fd,
      (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) =
        decMat (decFp P.p) P.n P.n (P.bF.getD l []) →
      ε x = (FP P.p (gkData P).1).dec (gepsE P l))
    (hall : ∀ S : Fin 3 → Fin P.d0 → ZMod P.p, (∃ i, S i ≠ 0) →
      ∃ (L : Type) (_ : Field L) (φ : bAlg Fd O S →+* L),
        P.need ≤ finrank (ZMod P.p) (annKer (bAlg Fd O S) φ)) :
    (ggreedy P os o1 o2).length = P.d0 ∧
      ∃ lam : (Fin P.d0 → ZMod P.p) → (FP P.p (gkData P).1).K,
        (∀ u v, lam (u + v) = lam u + lam v) ∧ (∀ (a : ZMod P.p) v, lam (a • v) = a • lam v) ∧
        GSys (K := (FP P.p (gkData P).1).K) Fd O P.need ε lam ∧
        ∀ i : Fin P.d0, lam (eU i) = (FP P.p (gkData P).1).dec ((ggreedy P os o1 o2).getD i []) := by
  classical
  have hc2 := hH.two
  have hFd := hH.field
  have hcn := hH.le
  have hO0 := hO.zero
  -- the selected factors exist
  have hfS : ∀ i (hi : i < P.d0), gjX P (os.getD i [], []) < (gqX P (os.getD i [], [])).1.length :=
    fun i hi => (gS_data hH hO0 _ _ (sing_h0 hO i hi) (sing_h1 hO i hi) rfl).2.1
      (hall _ ⟨0, eU_ne_zero _⟩)
  have hfP : ∀ k i (hk : k < P.d0) (hi : i < P.d0),
      gjX P (os.getD k [], os.getD i []) < (gqX P (os.getD k [], os.getD i [])).1.length :=
    fun k i hk hi => (gS_data hH hO0 _ _ (pair_h0 hO k i hk hi) (pair_h1 hO k i hk hi) rfl).2.1
      (hall _ ⟨0, eU_ne_zero _⟩)
  -- the tests for singletons and pairs
  have TS : ∀ i (hi : i < P.d0),
      (∀ y ∈ gcandY P (os.getD i [], []) (o1 + i),
        gextOK P (os.getD i [], []) y = true →
        ∃ ψ : bAlg Fd O (s1 (eU ⟨i, hi⟩)) →+* (FP P.p (gkData P).1).K,
          Good (K := (FP P.p (gkData P).1).K) Fd O P.need ε (s1 (eU ⟨i, hi⟩)) ψ ∧
          ψ ⟨O (eU ⟨i, hi⟩), op_mem_bAlg (s1 (eU ⟨i, hi⟩)) 0⟩ =
            (FP P.p (gkData P).1).dec (gvalE P (os.getD i [], []) y (os.getD i []))) ∧
      (∀ ψ : bAlg Fd O (s1 (eU ⟨i, hi⟩)) →+* (FP P.p (gkData P).1).K,
        Good (K := (FP P.p (gkData P).1).K) Fd O P.need ε (s1 (eU ⟨i, hi⟩)) ψ →
        ∃ y ∈ gcandY P (os.getD i [], []) (o1 + i),
          gextOK P (os.getD i [], []) y = true ∧
          (FP P.p (gkData P).1).dec (gvalE P (os.getD i [], []) y (os.getD i [])) =
            ψ ⟨O (eU ⟨i, hi⟩), op_mem_bAlg (s1 (eU ⟨i, hi⟩)) 0⟩) := by
    intro i hi
    obtain ⟨h1, h2⟩ := (hx1 i hi)
    have hv := ((gS_data hH hO0 _ _ (sing_h0 hO i hi) (sing_h1 hO i hi) rfl).1 (hfS i hi)).1
    have hrt := hroot _ h2 (by rw [h1]; exact hv)
    rw [h1] at hrt
    obtain ⟨hsound, hcomp⟩ := gtest_spec hH hO0 _ _ (sing_h0 hO i hi) (sing_h1 hO i hi) rfl
      (o1 + i) hKv (hfS i hi) hrt ε hε
    refine ⟨fun y hy hok => ?_, fun ψ hψ => ?_⟩
    · obtain ⟨ψ, hg, hv⟩ := hsound y hy hok
      exact ⟨ψ, hg, (hv _ _ (hO.dec i hi).symm).symm⟩
    · obtain ⟨y, hy, hok, hv⟩ := hcomp ψ hψ
      exact ⟨y, hy, hok, hv _ _ (hO.dec i hi).symm⟩
  have TP : ∀ k i (hk : k < P.d0) (hi : i < P.d0),
      (∀ y ∈ gcandY P (os.getD k [], os.getD i []) (o2 + k * P.d0 + i),
        gextOK P (os.getD k [], os.getD i []) y = true →
        ∃ ψ : bAlg Fd O (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) →+* (FP P.p (gkData P).1).K,
          Good (K := (FP P.p (gkData P).1).K) Fd O P.need ε (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) ψ ∧
          ψ ⟨O (eU ⟨k, hk⟩), op_mem_bAlg (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) 0⟩ =
            (FP P.p (gkData P).1).dec (gvalE P (os.getD k [], os.getD i []) y (os.getD k [])) ∧
          ψ ⟨O (eU ⟨i, hi⟩), op_mem_bAlg (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) 1⟩ =
            (FP P.p (gkData P).1).dec (gvalE P (os.getD k [], os.getD i []) y (os.getD i []))) ∧
      (∀ ψ : bAlg Fd O (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) →+* (FP P.p (gkData P).1).K,
        Good (K := (FP P.p (gkData P).1).K) Fd O P.need ε (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) ψ →
        ∃ y ∈ gcandY P (os.getD k [], os.getD i []) (o2 + k * P.d0 + i),
          gextOK P (os.getD k [], os.getD i []) y = true ∧
          (FP P.p (gkData P).1).dec (gvalE P (os.getD k [], os.getD i []) y (os.getD k [])) =
            ψ ⟨O (eU ⟨k, hk⟩), op_mem_bAlg (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) 0⟩ ∧
          (FP P.p (gkData P).1).dec (gvalE P (os.getD k [], os.getD i []) y (os.getD i [])) =
            ψ ⟨O (eU ⟨i, hi⟩), op_mem_bAlg (s2 (eU ⟨k, hk⟩) (eU ⟨i, hi⟩)) 1⟩) := by
    intro k i hk hi
    obtain ⟨h1, h2⟩ := (hx2 k i hk hi)
    have hv := ((gS_data hH hO0 _ _ (pair_h0 hO k i hk hi) (pair_h1 hO k i hk hi) rfl).1
      (hfP k i hk hi)).1
    have hrt := hroot _ h2 (by rw [h1]; exact hv)
    rw [h1] at hrt
    obtain ⟨hsound, hcomp⟩ := gtest_spec hH hO0 _ _ (pair_h0 hO k i hk hi)
      (pair_h1 hO k i hk hi) rfl (o2 + k * P.d0 + i) hKv (hfP k i hk hi) hrt ε hε
    refine ⟨fun y hy hok => ?_, fun ψ hψ => ?_⟩
    · obtain ⟨ψ, hg, hv⟩ := hsound y hy hok
      exact ⟨ψ, hg, (hv _ _ (hO.dec k hk).symm).symm, (hv _ _ (hO.dec i hi).symm).symm⟩
    · obtain ⟨y, hy, hok, hv⟩ := hcomp ψ hψ
      exact ⟨y, hy, hok, hv _ _ (hO.dec k hk).symm, hv _ _ (hO.dec i hi).symm⟩
  -- the global system
  have hsing : ∀ i : Fin P.d0, ∃ χ : bAlg Fd O (s1 (Pi.single i 1)) →+* (FP P.p (gkData P).1).K,
      P.need ≤ finrank (ZMod P.p) (annKer (bAlg Fd O (s1 (Pi.single i 1))) χ) := by
    intro i
    obtain ⟨hv, -, f, -, hc, -⟩ :=
      (gS_data hH hO0 _ _ (sing_h0 hO i.1 i.2) (sing_h1 hO i.1 i.2) rfl).1 (hfS i.1 i.2)
    have : Fact (Irreducible (FP P.p (ggX P (os.getD i.1 [], []))).toPoly) := ⟨hv.irreducible⟩
    obtain ⟨h1, h2⟩ := hx1 i.1 i.2
    have hrt := hroot _ h2 (by rw [h1]; exact hv)
    rw [h1] at hrt
    refine ⟨(tauY (F := FP P.p (ggX P (os.getD i.1 [], [])))
      (algebraMap (ZMod P.p) (FP P.p (gkData P).1).K) _ hrt).comp f, ?_⟩
    rw [annKer_comp_inj f _ (RingHom.injective _)]
    exact hc
  obtain ⟨lam1, hadd1, hsm1, hsys1⟩ := exists_sys_field hc2 hcn hFd hO.add hO.smul hall ε hsing
  have hG1 : GSys (K := (FP P.p (gkData P).1).K) Fd O P.need ε lam1 := fun S hS => by
    obtain ⟨ψ, h1, h2, h3⟩ := hsys1 S hS
    exact ⟨ψ, ⟨h1, h3⟩, h2⟩
  -- the invariant of the greedy fold
  have hinv : ∀ m ≤ P.d0,
      (∀ z ∈ (List.range m).foldl (gstep P os o1 o2) [], rd (FP P.p (gkData P).1) z = z) ∧
      (∀ i : Fin P.d0, (i : ℕ) < m →
        ∃ ψ : bAlg Fd O (s1 (eU i)) →+* (FP P.p (gkData P).1).K,
          Good (K := (FP P.p (gkData P).1).K) Fd O P.need ε _ ψ ∧
          ψ ⟨O (eU i), op_mem_bAlg (O := O) (s1 (eU i)) 0⟩ =
            (FP P.p (gkData P).1).dec (((List.range m).foldl (gstep P os o1 o2) []).getD i [])) ∧
      (∀ k i : Fin P.d0, (k : ℕ) < i → (i : ℕ) < m →
        ∃ ψ : bAlg Fd O (s2 (eU k) (eU i)) →+* (FP P.p (gkData P).1).K,
          Good (K := (FP P.p (gkData P).1).K) Fd O P.need ε _ ψ ∧
          ψ ⟨O (eU k), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 0⟩ =
            (FP P.p (gkData P).1).dec (((List.range m).foldl (gstep P os o1 o2) []).getD k []) ∧
          ψ ⟨O (eU i), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 1⟩ =
            (FP P.p (gkData P).1).dec (((List.range m).foldl (gstep P os o1 o2) []).getD i [])) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨by simp, fun i h => absurd h (Nat.not_lt_zero _),
        fun k i _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨hnorm, hs1, hs2⟩ := ih (by omega)
      have hmm : m < P.d0 := by omega
      have hlen := length_ggreedyFold P os o1 o2 m
      obtain ⟨t, hxs, hfix⟩ := greedy_crt hc2 hG1
        (fun i => (FP P.p (gkData P).1).dec (((List.range m).foldl (gstep P os o1 o2) []).getD i []))
        m hs1 hs2
      have htw := sys_twist hG1 t hfix
      obtain ⟨ψs, hgs, hvs⟩ := htw (s1 (eU ⟨m, hmm⟩)) ⟨0, eU_ne_zero _⟩
      obtain ⟨y, hy, hok, hyv⟩ := (TS m hmm).2 ψs hgs
      have hnormE : ∀ (S : FMat × FMat) (y : FElt) (M : FMat),
          rd (FP P.p (gkData P).1) (gvalE P S y M) = gvalE P S y M := fun S y M => by
        rw [gvalE, gkPres_eq]; exact rd_evalE hKv _ _
      have hx'cand : gvalE P (os.getD m [], []) y (os.getD m []) ∈ gcandX P os m (o1 + m) :=
        List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, hok⟩, rfl⟩
      have hx'val : (FP P.p (gkData P).1).dec (gvalE P (os.getD m [], []) y (os.getD m [])) =
          (GroupIso.W17FMaps.frobK (p := P.p) (FP P.p (gkData P).1).K ^ t)
            (lam1 (eU ⟨m, hmm⟩)) :=
        hyv.trans (hvs _ 0 rfl)
      have hmemF : ∀ k < m, ((List.range m).foldl (gstep P os o1 o2) []).getD k [] ∈
          (List.range m).foldl (gstep P os o1 o2) [] := fun k hk => by
        rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]; exact List.getElem_mem _
      have hpass : ∀ k < m, gpairOK P os k m (o2 + k * P.d0 + m)
          (((List.range m).foldl (gstep P os o1 o2) []).getD k [])
          (gvalE P (os.getD m [], []) y (os.getD m [])) = true := by
        intro k hk
        obtain ⟨ψp, hgp, hvp⟩ := htw (s2 (eU ⟨k, by omega⟩) (eU ⟨m, hmm⟩)) ⟨0, eU_ne_zero _⟩
        obtain ⟨y', hy', hok', hv0, hv1⟩ := (TP k m (by omega) hmm).2 ψp hgp
        rw [gpairOK, List.any_eq_true]
        refine ⟨y', hy', ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq]
        refine ⟨⟨hok', ?_⟩, ?_⟩
        · refine eq_of_dec_eq hKv (hnormE _ _ _) (hnorm _ (hmemF k hk)) ?_
          exact (hv0.trans (hvp _ 0 rfl)).trans (hxs ⟨k, by omega⟩ hk).symm
        · refine eq_of_dec_eq hKv (hnormE _ _ _) (hnormE _ _ _) ?_
          exact (hv1.trans (hvp _ 1 rfl)).trans hx'val.symm
      -- the pick
      have hL : gvalE P (os.getD m [], []) y (os.getD m []) ∈
          (gcandX P os m (o1 + m)).filter (fun x => (List.range m).all fun k =>
            gpairOK P os k m (o2 + k * P.d0 + m)
              (((List.range m).foldl (gstep P os o1 o2) []).getD k []) x) :=
        List.mem_filter.2 ⟨hx'cand, by
          rw [List.all_eq_true]; intro k hk; exact hpass k (List.mem_range.1 hk)⟩
      have hpick : ((gcandX P os m (o1 + m)).filter (fun x => (List.range m).all fun k =>
            gpairOK P os k m (o2 + k * P.d0 + m)
              (((List.range m).foldl (gstep P os o1 o2) []).getD k []) x)).headD [] ∈
          (gcandX P os m (o1 + m)).filter (fun x => (List.range m).all fun k =>
            gpairOK P os k m (o2 + k * P.d0 + m)
              (((List.range m).foldl (gstep P os o1 o2) []).getD k []) x) := by
        revert hL
        cases ((gcandX P os m (o1 + m)).filter (fun x => (List.range m).all fun k =>
            gpairOK P os k m (o2 + k * P.d0 + m)
              (((List.range m).foldl (gstep P os o1 o2) []).getD k []) x)) with
        | nil => intro h; simp at h
        | cons a l => intro _; exact List.mem_cons_self
      obtain ⟨hpc, hpp⟩ := List.mem_filter.1 hpick
      rw [List.all_eq_true] at hpp
      obtain ⟨y0, hy0f, hy0e⟩ := List.mem_map.1 hpc
      obtain ⟨hy0, hok0⟩ := List.mem_filter.1 hy0f
      rw [ggreedy_succ, gstep]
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
          rw [gpairOK, List.any_eq_true] at hpk
          obtain ⟨y', hy', hpk⟩ := hpk
          simp only [Bool.and_eq_true, beq_iff_eq] at hpk
          obtain ⟨⟨hok', he0⟩, he1⟩ := hpk
          obtain ⟨ψ, hg, hv0, hv1⟩ := (TP k m k.2 hmm).1 y' hy' hok'
          refine ⟨ψ, hg, ?_, ?_⟩
          · rw [hv0, he0, List.getD_append _ _ _ _ (by rw [hlen]; exact hk)]
          · rw [hv1, he1, List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self]
            rfl
  obtain ⟨-, hs1, hs2⟩ := hinv P.d0 le_rfl
  obtain ⟨t, hxs, hfix⟩ := greedy_crt hc2 hG1
    (fun i => (FP P.p (gkData P).1).dec
      (((List.range P.d0).foldl (gstep P os o1 o2) []).getD i []))
    P.d0 hs1 hs2
  refine ⟨length_ggreedyFold P os o1 o2 _,
    fun v => (GroupIso.W17FMaps.frobK (p := P.p) (FP P.p (gkData P).1).K ^ t) (lam1 v),
    fun u v => by dsimp only; rw [hadd1, map_add], fun a v => by dsimp only; rw [hsm1, map_smul],
    sys_twist hG1 t hfix, fun i => (hxs i i.2).symm⟩

end GreedySpec

/-! ### Correctness of the algorithm -/

section Final

variable {P : FSIn} [hp : Fact P.p.Prime]
  {Fd : Subalgebra (ZMod P.p) (Matrix (Fin P.n) (Fin P.n) (ZMod P.p))}

/-- An additive, `F_p`-homogeneous map on `F_p^{d₀}` is determined by its values on the unit
vectors. -/
theorem glin_eq_sum {M : Type*} [AddCommGroup M] [Module (ZMod P.p) M]
    (lam : (Fin P.d0 → ZMod P.p) → M) (hadd : ∀ u v, lam (u + v) = lam u + lam v)
    (hsm : ∀ (a : ZMod P.p) v, lam (a • v) = a • lam v) (v : Fin P.d0 → ZMod P.p) :
    lam v = ∑ i, v i • lam (eU i) := by
  let lamA : (Fin P.d0 → ZMod P.p) →+ M := AddMonoidHom.mk' lam hadd
  have hv : v = ∑ i, v i • (eU i : Fin P.d0 → ZMod P.p) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  conv_lhs => rw [hv]
  rw [show lam (∑ i, v i • (eU i : Fin P.d0 → ZMod P.p)) =
    lamA (∑ i, v i • (eU i : Fin P.d0 → ZMod P.p)) from rfl, map_sum]
  exact Finset.sum_congr rfl fun i _ => hsm _ _

/-- **Correctness of `fsGen`** (`tensor:putting-field-values-one-field`): a field `𝕂 ≤ Mat_L(F_p)`, an embedding
`ε : 𝔽 → 𝕂` with the listed images of the basis of `𝔽`, and, for each tensor all of whose triples
of marks with a nonzero entry pass (a field quotient whose kernel annihilates at least `need`
dimensions), a compatible field-value system with the listed values on the unit vectors. -/
theorem fsGen_spec (hH : FdHyp P Fd)
    {Ox Oy : (Fin P.d0 → ZMod P.p) → Matrix (Fin P.n) (Fin P.n) (ZMod P.p)}
    (hOx : OpHyp P P.ox Ox) (hOy : OpHyp P P.oy Oy) :
    ∃ (K : Subalgebra (ZMod P.p) (Matrix (Fin (fsGen P).1) (Fin (fsGen P).1) (ZMod P.p)))
      (_ : IsField K) (ε : Fd →+* K),
      (∀ (x : Fd) (i : ℕ), i < P.bF.length →
        (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) =
          decMat (decFp P.p) P.n P.n (P.bF.getD i []) →
        (ε x : Matrix (Fin (fsGen P).1) (Fin (fsGen P).1) (ZMod P.p)) =
          decMat (decFp P.p) (fsGen P).1 (fsGen P).1 ((fsGen P).2.1.getD i [])) ∧
      ((∀ S : Fin 3 → Fin P.d0 → ZMod P.p, (∃ i, S i ≠ 0) →
          ∃ (L : Type) (_ : Field L) (φ : bAlg Fd Ox S →+* L),
            P.need ≤ finrank (ZMod P.p) (annKer (bAlg Fd Ox S) φ)) →
        CompSys Fd Ox P.need K ε
          (GroupIso.W16T3b.lamM P.p (fsGen P).1 P.d0 (fsGen P).2.2.1)) ∧
      ((∀ S : Fin 3 → Fin P.d0 → ZMod P.p, (∃ i, S i ≠ 0) →
          ∃ (L : Type) (_ : Field L) (φ : bAlg Fd Oy S →+* L),
            P.need ≤ finrank (ZMod P.p) (annKer (bAlg Fd Oy S) φ)) →
        CompSys Fd Oy P.need K ε
          (GroupIso.W16T3b.lamM P.p (fsGen P).1 P.d0 (fsGen P).2.2.2)) := by
  obtain ⟨hKv, hroot⟩ := gkData_spec hH hOx hOy
  have : Fact (Irreducible (FP P.p (gkData P).1).toPoly) := ⟨hKv.irreducible⟩
  have := finite_K _ hKv
  obtain ⟨ε', hε'⟩ := geps_spec hH hOx hOy
  have hinj : Function.Injective (regM hKv) := Algebra.leftMulMatrix_injective _
  let e := AlgEquiv.ofInjective (regM hKv) hinj
  have he : ∀ z, ((e z : (regM hKv).range) : Matrix (Fin (FP P.p (gkData P).1).deg)
      (Fin (FP P.p (gkData P).1).deg) (ZMod P.p)) = regM hKv z :=
    fun z => AlgEquiv.ofInjective_apply _ hinj z
  have hfield : IsField (regM hKv).range :=
    MulEquiv.isField (Field.toIsField (FP P.p (gkData P).1).K) e.symm.toMulEquiv
  -- the systems of the two tensors
  have hsysX : ∀ (os : List FMat) (O : (Fin P.d0 → ZMod P.p) → Matrix (Fin P.n) (Fin P.n) (ZMod P.p))
      (hO : OpHyp P os O) (o1 o2 : ℕ) (lT : List FMat),
      (∀ i < P.d0, (gpolys P).getD (o1 + i) [] = ggX P (os.getD i [], []) ∧
        o1 + i < (gpolys P).length) →
      (∀ k i, k < P.d0 → i < P.d0 →
        (gpolys P).getD (o2 + k * P.d0 + i) [] = ggX P (os.getD k [], os.getD i []) ∧
          o2 + k * P.d0 + i < (gpolys P).length) →
      lT = (ggreedy P os o1 o2).map (regL (gkPres P)) →
      (∀ S : Fin 3 → Fin P.d0 → ZMod P.p, (∃ i, S i ≠ 0) →
        ∃ (L : Type) (_ : Field L) (φ : bAlg Fd O S →+* L),
          P.need ≤ finrank (ZMod P.p) (annKer (bAlg Fd O S) φ)) →
      CompSys Fd O P.need (regM hKv).range (e.toRingEquiv.toRingHom.comp ε')
        (GroupIso.W16T3b.lamM P.p (FP P.p (gkData P).1).deg P.d0 lT) := by
    intro os O hO o1 o2 lT hx1 hx2 hlT hall
    obtain ⟨hlen, lam, hadd, hsm, hG, hval⟩ :=
      ggreedy_spec hH hO o1 o2 hx1 hx2 hKv hroot ε' hε' hall
    have hlam : ∀ v, GroupIso.W16T3b.lamM P.p (FP P.p (gkData P).1).deg P.d0 lT v =
        regM hKv (lam v) := by
      intro v
      rw [glin_eq_sum lam hadd hsm v, map_sum, GroupIso.W16T3b.lamM]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hval i, hlT, List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact i.2),
        List.getElem_map, gkPres_eq, decMat_regL hKv,
        ← List.getD_eq_getElem _ [] (by rw [hlen]; exact i.2)]
    intro S hS
    obtain ⟨ψ, ⟨hF, hA⟩, hO'⟩ := hG S hS
    refine ⟨e.toRingEquiv.toRingHom.comp ψ, fun x hx => ?_, fun x i hx => ?_, ?_⟩
    · show e (ψ x) = e (ε' ⟨x, hx⟩)
      rw [hF x hx]
    · show (e (ψ x)).1 = _
      rw [he, hO' x i hx, hlam]
    · rw [annKer_comp_inj ψ e.toRingEquiv.toRingHom e.toRingEquiv.injective]; exact hA
  refine ⟨(regM hKv).range, hfield, e.toRingEquiv.toRingHom.comp ε', fun x i hi hx => ?_, ?_, ?_⟩
  · show (e (ε' x)).1 = _
    rw [he, hε' i hi x hx]
    show _ = decMat (decFp P.p) (FP P.p (gkData P).1).deg (FP P.p (gkData P).1).deg
      (((List.range P.bF.length).map (fun i => regL (gkPres P) (gepsE P i))).getD i [])
    rw [getD_map_range _ _ _ hi, gkPres_eq, decMat_regL hKv]
  · intro hall
    exact hsysX P.ox Ox hOx 1 (1 + 2 * P.d0) _
      (fun i hi => ⟨gpolys_x1 P i hi, by rw [gpolys_length]; omega⟩)
      (fun k i hk hi => ⟨gpolys_x2 P k i hk hi, by rw [gpolys_length]; nlinarith⟩) rfl hall
  · intro hall
    exact hsysX P.oy Oy hOy (1 + P.d0) (1 + 2 * P.d0 + P.d0 * P.d0) _
      (fun i hi => ⟨gpolys_y1 P i hi, by rw [gpolys_length]; omega⟩)
      (fun k i hk hi => ⟨gpolys_y2 P k i hk hi, by rw [gpolys_length]; nlinarith⟩) rfl hall

end Final

end GroupIso.W19FSys
