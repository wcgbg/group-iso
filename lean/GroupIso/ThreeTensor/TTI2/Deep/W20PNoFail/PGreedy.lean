import GroupIso.ThreeTensor.TTI2.Deep.W19FSys.Spec

/-!
# The greedy choice for compatible systems given on singletons and pairs

Variants of `W18FMaps.greedy_crt` and `W19FSys.ggreedy_spec` (`tensor:compatible-field-quotients`) whose
hypothesis is a family of good ring maps on the singleton and pair algebras of the unit vectors
only, instead of a compatible system on all triples of the linear operator map `O`: in the patterns
with at least two pairs the listed operators are the projected operators of chosen admissible marks
of the unit vectors, whose algebras lie in the projected tuple algebras of
`tensor:projected-pairing-contractions`, while the triples of the linear
extension `O` are not controlled.

* `greedy_crt12`: values `xᵢ` with good singleton and pair embeddings are `τ^t(λᵢ)` for one power
  `τ^t` of the Frobenius fixing `ε(𝔽)`, if the `λᵢ` also have good singleton and pair embeddings;
* `ggreedy_spec12`: the greedy values of `W19FSys.ggreedy` are such a twist.

Not a numbered environment; all proved.
-/

namespace GroupIso.W20PNoFail

open Matrix Module
open GroupIso.W14T23 (annKer)
open GroupIso.W17FMaps (bAlg fd_le_bAlg op_mem_bAlg s1 s2 frobK ker_eq_of_large exists_frob_of_ker
  fixZ sub_mem_fixZ smul_eq_of_mem_fixZ exists_nat_of_addSubgroup)
open GroupIso.W18FMaps (FP evalR eU eU_ne_zero Good eq_of_dec_eq rd_evalE annKer_comp_inj)
open GroupIso.W19FSys (FSIn FdHyp OpHyp gpolys gkData grootL gepsE ggX gstep ggreedy gcandX
  gcandY gpairOK gextOK gvalE gjX gqX gS_data gtest_spec sing_h0 sing_h1 pair_h0 pair_h1
  ggreedy_succ length_ggreedyFold gkPres_eq)
open GroupIso.MTC.Alg (rd)

section Greedy

variable {p : ℕ} [Fact p.Prime] {n d0 : ℕ}
  {Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
  {O : (Fin d0 → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p)} {c : ℕ}
  {K : Type} [Field K] [Finite K] [Algebra (ZMod p) K]

/-- A good ring map twisted by a Frobenius power fixing `ε(𝔽)` is good. -/
theorem good_twist {ε : Fd →+* K} {S : Fin 3 → Fin d0 → ZMod p} {ψ : bAlg Fd O S →+* K}
    (h : Good Fd O c ε S ψ) (t : ℕ) (hfix : ∀ x, (frobK (p := p) K ^ t) (ε x) = ε x) :
    Good Fd O c ε S ((frobK (p := p) K ^ t).toRingEquiv.toRingHom.comp ψ) := by
  obtain ⟨hF, hA⟩ := h
  refine ⟨fun x hx => ?_, ?_⟩
  · show (frobK (p := p) K ^ t) (ψ x) = ε ⟨x, hx⟩
    rw [hF x hx, hfix]
  · rw [annKer_comp_inj _ _ (frobK (p := p) K ^ t).injective]; exact hA

/-- **The greedy values are a Frobenius twist of given values** (`tensor:compatible-field-quotients`): if the
`λᵢ` and the `xᵢ`, `i < m`, are the values of good ring maps on the singleton algebras of the `eᵢ`
and, in pairs, on the pair algebras of `(eₖ, eᵢ)`, then `xᵢ = τ^t(λᵢ)` for one power `τ^t` of the
Frobenius fixing `ε(𝔽)`. -/
theorem greedy_crt12 (hc : n < 2 * c) {ε : Fd →+* K} {lam : Fin d0 → K}
    (h1 : ∀ i : Fin d0, ∃ ψ : bAlg Fd O (s1 (eU i)) →+* K,
      Good Fd O c ε _ ψ ∧ ψ ⟨O (eU i), op_mem_bAlg (O := O) (s1 (eU i)) 0⟩ = lam i)
    (h2 : ∀ k i : Fin d0, ∃ ψ : bAlg Fd O (s2 (eU k) (eU i)) →+* K, Good Fd O c ε _ ψ ∧
        ψ ⟨O (eU k), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 0⟩ = lam k ∧
        ψ ⟨O (eU i), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 1⟩ = lam i)
    (xs : Fin d0 → K) (m : ℕ)
    (h0 : ∀ i : Fin d0, (i : ℕ) < m → ∃ ψ : bAlg Fd O (s1 (eU i)) →+* K,
      Good Fd O c ε _ ψ ∧ ψ ⟨O (eU i), op_mem_bAlg (O := O) (s1 (eU i)) 0⟩ = xs i)
    (hpair : ∀ k i : Fin d0, (k : ℕ) < i → (i : ℕ) < m →
      ∃ ψ : bAlg Fd O (s2 (eU k) (eU i)) →+* K, Good Fd O c ε _ ψ ∧
        ψ ⟨O (eU k), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 0⟩ = xs k ∧
        ψ ⟨O (eU i), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 1⟩ = xs i) :
    ∃ t : ℕ, (∀ i : Fin d0, (i : ℕ) < m → xs i = (frobK (p := p) K ^ t) (lam i)) ∧
      ∀ x, (frobK (p := p) K ^ t) (ε x) = ε x := by
  classical
  set τ := frobK (p := p) K with hτ
  -- a good ring map is a Frobenius twist of a given good ring map
  have htw : ∀ S (ψ1 ψ : bAlg Fd O S →+* K), Good Fd O c ε S ψ1 → Good Fd O c ε S ψ →
      ∃ a : ℕ, (∀ x, (τ ^ a) (ε x) = ε x) ∧ ∀ x, ψ x = (τ ^ a) (ψ1 x) := by
    intro S ψ1 ψ ⟨hF1, hA1⟩ ⟨hF, hA⟩
    obtain ⟨a, ha⟩ := exists_frob_of_ker (p := p) ψ1 ψ (ker_eq_of_large ψ1 ψ hc hA1 hA)
    refine ⟨a, fun x => ?_, ha⟩
    have hx : ((⟨x, fd_le_bAlg S x.2⟩ : bAlg Fd O S) : Matrix (Fin n) (Fin n) (ZMod p)) ∈ Fd :=
      x.2
    have e1 := hF ⟨x, fd_le_bAlg S x.2⟩ hx
    have e2 := hF1 ⟨x, fd_le_bAlg S x.2⟩ hx
    rw [ha, e2] at e1
    exact e1
  -- the singleton exponents
  have hsing : ∀ i : Fin d0, (i : ℕ) < m → ∃ a : ℕ, (∀ x, (τ ^ a) (ε x) = ε x) ∧
      xs i = (τ ^ a) (lam i) := by
    intro i hi
    obtain ⟨ψ, hg, hv⟩ := h0 i hi
    obtain ⟨ψ1, hg1, hv1⟩ := h1 i
    obtain ⟨a, hfa, ha⟩ := htw _ ψ1 ψ hg1 hg
    exact ⟨a, hfa, by rw [← hv, ha, hv1]⟩
  choose! a hfa ha using hsing
  -- the moduli
  have hmod : ∀ X : Set K, ∃ M : ℕ, ∀ z, z ∈ fixZ τ X ↔ (M : ℤ) ∣ z := fun X =>
    exists_nat_of_addSubgroup _
  obtain ⟨Mε, hMε⟩ := hmod (Set.range ε)
  choose M hM using fun i : Fin d0 => hmod {lam i}
  have hfixε : ∀ b : ℕ, (∀ x, (τ ^ b) (ε x) = ε x) → (b : ℤ) ∈ fixZ τ (Set.range ε) := by
    intro b hb y hy
    obtain ⟨x, rfl⟩ := hy
    rw [zpow_natCast, AlgEquiv.smul_def, hb]
  let Mo : Option (Fin d0) → ℕ := fun o => o.elim Mε M
  let bo : Option (Fin d0) → ℤ := fun o => o.elim 0 fun i => (a i : ℤ)
  let Sset : Finset (Option (Fin d0)) :=
    insert none ((Finset.univ.filter fun i : Fin d0 => (i : ℕ) < m).map Function.Embedding.some)
  -- compatibility of a pair of marks
  have hpk : ∀ k i : Fin d0, (k : ℕ) < i → (i : ℕ) < m →
      ((M k).gcd (M i) : ℤ) ∣ (a k : ℤ) - a i := by
    intro k i hki him
    obtain ⟨ψ, hg, hvk, hvi⟩ := hpair k i hki him
    obtain ⟨ψ1, hg1, hvk1, hvi1⟩ := h2 k i
    obtain ⟨b, -, hb⟩ := htw _ ψ1 ψ hg1 hg
    have hb0 : ψ ⟨O (eU k), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 0⟩ =
        (τ ^ b) (lam k) := by rw [hb, hvk1]
    have hb1 : ψ ⟨O (eU i), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 1⟩ =
        (τ ^ b) (lam i) := by rw [hb, hvi1]
    have e1 : (τ ^ b) (lam k) = (τ ^ a k) (lam k) := by
      rw [← hb0, hvk, ha k (by omega)]
    have e2 : (τ ^ b) (lam i) = (τ ^ a i) (lam i) := by
      rw [← hb1, hvi, ha i him]
    have d1 := (hM k _).1 (sub_mem_fixZ τ {lam k} b (a k) fun x hx => by
      rw [Set.mem_singleton_iff.1 hx, zpow_natCast, zpow_natCast, AlgEquiv.smul_def,
        AlgEquiv.smul_def, e1])
    have d2 := (hM i _).1 (sub_mem_fixZ τ {lam i} b (a i) fun x hx => by
      rw [Set.mem_singleton_iff.1 hx, zpow_natCast, zpow_natCast, AlgEquiv.smul_def,
        AlgEquiv.smul_def, e2])
    have := dvd_sub ((Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right (M k) (M i))).trans d2)
      ((Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left (M k) (M i))).trans d1)
    have e : (b : ℤ) - a i - (b - a k) = a k - a i := by ring
    rw [e] at this
    exact this
  obtain ⟨c0, hc0⟩ := ThreeTensor.exists_int_crt Sset Mo bo (by
    intro o ho o' ho'
    simp only [Sset, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.some_apply] at ho ho'
    rcases ho with rfl | ⟨k, hk, rfl⟩ <;> rcases ho' with rfl | ⟨i, hi, rfl⟩
    · simp
    · have := (hMε _).1 (hfixε _ (hfa i hi))
      simp only [Mo, bo, Option.elim]
      exact (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)).trans (by simpa using this)
    · have := (hMε _).1 (hfixε _ (hfa k hk))
      simp only [Mo, bo, Option.elim]
      exact (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)).trans (by simpa using this)
    · simp only [Mo, bo, Option.elim]
      rcases lt_trichotomy (k : ℕ) i with hlt | heq | hgt
      · exact hpk k i hlt hi
      · rw [Fin.ext heq]; simp
      · have := hpk i k hgt hk
        rw [Nat.gcd_comm]
        have e : (a k : ℤ) - a i = -((a i : ℤ) - a k) := by ring
        rw [e]
        exact this.neg_right)
  -- reduce the exponent modulo the order of the Frobenius
  set N := orderOf τ with hN
  have hNpos : 0 < N := by
    rw [hN, hτ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    have : Module.Finite (ZMod p) K := Module.Finite.of_finite
    exact Module.finrank_pos
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hτc : τ ^ c0 = τ ^ (c0 % N).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg c0 hN'), hN, zpow_mod_orderOf]
  have hnone : none ∈ Sset := Finset.mem_insert_self _ _
  have hsome : ∀ i : Fin d0, (i : ℕ) < m → some i ∈ Sset := fun i hi =>
    Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨i, by simp [hi], rfl⟩)
  refine ⟨(c0 % N).toNat, fun i hi => ?_, fun x => ?_⟩
  · have hfix : c0 - a i ∈ fixZ τ {lam i} := (hM i _).2 (by simpa [Mo, bo] using hc0 _ (hsome i hi))
    have key := smul_eq_of_mem_fixZ τ _ _ _ hfix _ (Set.mem_singleton _)
    rw [zpow_natCast, AlgEquiv.smul_def, AlgEquiv.smul_def, hτc] at key
    rw [ha i hi, ← key]
  · have hfix : c0 ∈ fixZ τ (Set.range ε) := (hMε _).2 (by simpa [Mo, bo] using hc0 _ hnone)
    have key := hfix (ε x) ⟨x, rfl⟩
    rw [AlgEquiv.smul_def, hτc] at key
    exact key

end Greedy

section GreedySpec

variable {P : FSIn} [hp : Fact P.p.Prime]
  {Fd : Subalgebra (ZMod P.p) (Matrix (Fin P.n) (Fin P.n) (ZMod P.p))}

/-- **The greedy values are a twist of given singleton and pair values** (`tensor:compatible-field-quotients`):
if the singleton and pair algebras of the unit vectors have field quotients with annihilators of
dimension at least `need`, and the values `λᵢ` have good singleton and pair embeddings into `𝕂`,
the greedy values of `W19FSys.ggreedy` (singleton roots with indices `o₁ + i`, pair roots with
indices `o₂ + k d₀ + i`) are `τ^t(λᵢ)` for one power `τ^t` of the Frobenius fixing `ε(𝔽)`. -/
theorem ggreedy_spec12 (hH : FdHyp P Fd) {os : List FMat}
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
    (hp1 : ∀ i : Fin P.d0, ∃ (L : Type) (_ : Field L) (φ : bAlg Fd O (s1 (eU i)) →+* L),
      P.need ≤ finrank (ZMod P.p) (annKer (bAlg Fd O (s1 (eU i))) φ))
    (hp2 : ∀ k i : Fin P.d0, ∃ (L : Type) (_ : Field L)
      (φ : bAlg Fd O (s2 (eU k) (eU i)) →+* L),
      P.need ≤ finrank (ZMod P.p) (annKer (bAlg Fd O (s2 (eU k) (eU i))) φ))
    (lam1 : Fin P.d0 → (FP P.p (gkData P).1).K)
    (h1 : ∀ i : Fin P.d0, ∃ ψ : bAlg Fd O (s1 (eU i)) →+* (FP P.p (gkData P).1).K,
      Good Fd O P.need ε _ ψ ∧ ψ ⟨O (eU i), op_mem_bAlg (O := O) (s1 (eU i)) 0⟩ = lam1 i)
    (h2 : ∀ k i : Fin P.d0, ∃ ψ : bAlg Fd O (s2 (eU k) (eU i)) →+* (FP P.p (gkData P).1).K,
      Good Fd O P.need ε _ ψ ∧
        ψ ⟨O (eU k), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 0⟩ = lam1 k ∧
        ψ ⟨O (eU i), op_mem_bAlg (O := O) (s2 (eU k) (eU i)) 1⟩ = lam1 i) :
    (ggreedy P os o1 o2).length = P.d0 ∧
      ∃ t : ℕ, (∀ x, (GroupIso.W17FMaps.frobK (p := P.p) (FP P.p (gkData P).1).K ^ t) (ε x) = ε x) ∧
        ∀ i : Fin P.d0, (FP P.p (gkData P).1).dec ((ggreedy P os o1 o2).getD i []) =
          (GroupIso.W17FMaps.frobK (p := P.p) (FP P.p (gkData P).1).K ^ t) (lam1 i) := by
  classical
  have hc2 := hH.two
  have hFd := hH.field
  have hcn := hH.le
  have hO0 := hO.zero
  -- the selected factors exist
  have hfS : ∀ i (hi : i < P.d0), gjX P (os.getD i [], []) < (gqX P (os.getD i [], [])).1.length :=
    fun i hi => (gS_data hH hO0 _ _ (sing_h0 hO i hi) (sing_h1 hO i hi) rfl).2.1
      (hp1 ⟨i, hi⟩)
  have hfP : ∀ k i (hk : k < P.d0) (hi : i < P.d0),
      gjX P (os.getD k [], os.getD i []) < (gqX P (os.getD k [], os.getD i [])).1.length :=
    fun k i hk hi => (gS_data hH hO0 _ _ (pair_h0 hO k i hk hi) (pair_h1 hO k i hk hi) rfl).2.1
      (hp2 ⟨k, hk⟩ ⟨i, hi⟩)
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
            (FP P.p (gkData P).1).dec
              (((List.range m).foldl (gstep P os o1 o2) []).getD i [])) := by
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
      obtain ⟨t, hxs, hfix⟩ := greedy_crt12 hc2 h1 h2
        (fun i => (FP P.p (gkData P).1).dec
          (((List.range m).foldl (gstep P os o1 o2) []).getD i []))
        m hs1 hs2
      obtain ⟨ψ1, hg1, hv1⟩ := h1 ⟨m, hmm⟩
      have hgs := good_twist hg1 t hfix
      set ψs := (GroupIso.W17FMaps.frobK (p := P.p) (FP P.p (gkData P).1).K ^
        t).toRingEquiv.toRingHom.comp ψ1
      have hvs0 : ψs ⟨O (eU ⟨m, hmm⟩), op_mem_bAlg (O := O) (s1 (eU ⟨m, hmm⟩)) 0⟩ =
          (GroupIso.W17FMaps.frobK (p := P.p) (FP P.p (gkData P).1).K ^ t) (lam1 ⟨m, hmm⟩) := by
        show (GroupIso.W17FMaps.frobK (p := P.p) (FP P.p (gkData P).1).K ^ t) (ψ1 _) = _
        rw [hv1]
      obtain ⟨y, hy, hok, hyv⟩ := (TS m hmm).2 ψs hgs
      have hnormE : ∀ (S : FMat × FMat) (y : FElt) (M : FMat),
          rd (FP P.p (gkData P).1) (gvalE P S y M) = gvalE P S y M := fun S y M => by
        rw [gvalE, gkPres_eq]; exact rd_evalE hKv _ _
      have hx'cand : gvalE P (os.getD m [], []) y (os.getD m []) ∈ gcandX P os m (o1 + m) :=
        List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, hok⟩, rfl⟩
      have hx'val : (FP P.p (gkData P).1).dec (gvalE P (os.getD m [], []) y (os.getD m [])) =
          (GroupIso.W17FMaps.frobK (p := P.p) (FP P.p (gkData P).1).K ^ t)
            (lam1 ⟨m, hmm⟩) :=
        hyv.trans hvs0
      have hmemF : ∀ k < m, ((List.range m).foldl (gstep P os o1 o2) []).getD k [] ∈
          (List.range m).foldl (gstep P os o1 o2) [] := fun k hk => by
        rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]; exact List.getElem_mem _
      have hpass : ∀ k < m, gpairOK P os k m (o2 + k * P.d0 + m)
          (((List.range m).foldl (gstep P os o1 o2) []).getD k [])
          (gvalE P (os.getD m [], []) y (os.getD m [])) = true := by
        intro k hk
        obtain ⟨ψq, hgq, hvq0, hvq1⟩ := h2 ⟨k, by omega⟩ ⟨m, hmm⟩
        have hgp := good_twist hgq t hfix
        obtain ⟨y', hy', hok', hv0, hv1⟩ := (TP k m (by omega) hmm).2 _ hgp
        rw [gpairOK, List.any_eq_true]
        refine ⟨y', hy', ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq]
        refine ⟨⟨hok', ?_⟩, ?_⟩
        · refine eq_of_dec_eq hKv (hnormE _ _ _) (hnorm _ (hmemF k hk)) ?_
          refine hv0.trans ?_
          show (GroupIso.W17FMaps.frobK (p := P.p) (FP P.p (gkData P).1).K ^ t) (ψq _) = _
          rw [hvq0]
          exact (hxs ⟨k, by omega⟩ hk).symm
        · refine eq_of_dec_eq hKv (hnormE _ _ _) (hnormE _ _ _) ?_
          refine hv1.trans ?_
          show (GroupIso.W17FMaps.frobK (p := P.p) (FP P.p (gkData P).1).K ^ t) (ψq _) = _
          rw [hvq1]
          exact hx'val.symm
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
  obtain ⟨t, hxs, hfix⟩ := greedy_crt12 hc2 h1 h2
    (fun i => (FP P.p (gkData P).1).dec
      (((List.range P.d0).foldl (gstep P os o1 o2) []).getD i []))
    P.d0 hs1 hs2
  exact ⟨length_ggreedyFold P os o1 o2 _, t, hfix, fun i => hxs i i.2⟩

end GreedySpec

end GroupIso.W20PNoFail
