import GroupIso.ThreeTensor.TTI2.Deep.W19FSys.Alg
import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Test

/-!
# Compatible field-value systems from listed operators: the field quotients and the tests

The hypotheses of the generic construction (`FdHyp`: `𝔽 ≤ Mat_n(F_p)` is a field spanned by the
listed basis, `p^n ≤ budget`, `n < 2 need`, `need ≤ n`; `OpHyp`: the listed operators of the unit
vectors decode to the values of an `F_p`-linear operator map `O`), and the facts of
`W18FMaps.Data` and `W18FMaps.Test` in this setting:

* `gF_data`: the first factor of `𝔽` from `struct:algebra` is an isomorphic field with the listed
  images of the basis;
* `gS_data`: the selected factor of the algebra `𝓑_T = ⟨𝔽, O(T₀), O(T₁)⟩` of a triple
  `T = (T₀, T₁, 0)` of marks is a field quotient with a large annihilator, of degree at most `n`
  (`tensor:compatible-field-quotients`), computed at listed matrices by `piE`; it exists when `𝓑_T` has a field
  quotient whose kernel annihilates at least `need` dimensions;
* `gtest_spec`: soundness and completeness of the embedding tests (`tensor:compatible-field-quotients`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W19FSys

open Matrix Module
open GroupIso.W14T23 (annKer)
open GroupIso.W15T23 (entL degL annDim annC mem_E_iff finrank_annC exists_field_quot_iff)
open GroupIso.W17FMaps (bAlg fd_le_bAlg op_mem_bAlg)
open GroupIso.W18FMaps (FP selJ selJ_spec piE coordL_spec finrank_K finite_K exists_facH facH_basis
  first_factor finrank_le_of_annKer annKer_eq_top eq_zero_of_isField annKer_comp_inj
  ringHom_zsmul' dec_combE evalR tauY tauY_dec tauY_root tauY_congr eq_tauY evalR_map dec_evalE
  dec_frobIt frobIt candY eq_of_dec_eq rd_evalE frobK_pow_apply eU Good)
open GroupIso.FqLA (getD_map_range)
open GroupIso.ThreeTensor.Alg2 (span_envBasis envBasis_wellFormed)

theorem dec_nil (p n m : ℕ) [NeZero p] : decMat (decFp p) n m ([] : FMat) = 0 := by
  ext r s; simp [decMat, decFp]

/-! ### The hypotheses -/

/-- The listed basis of `𝔽` as an instance of `struct:algebra`. -/
abbrev gfI (P : FSIn) : AlgInst := ⟨P.p, P.n, P.bF, P.budget⟩

/-- The listed algebra of `S` as an instance of `struct:algebra`. -/
noncomputable abbrev gbI (P : FSIn) (S : FMat × FMat) : AlgInst := ⟨P.p, P.n, gbX P S, P.budget⟩

/-- **The hypotheses on the scalar field**: `𝔽 ≤ Mat_n(F_p)` is a field spanned by the decoded
listed basis (of well-formed matrices), `0 < n`, `p^n ≤ budget`, and the threshold satisfies
`n < 2 need`, `need ≤ n` (annihilators of dimension at least `a - r` with `2r < a`,
`tensor:compatible-field-quotients`). -/
structure FdHyp (P : FSIn) (Fd : Subalgebra (ZMod P.p) (Matrix (Fin P.n) (Fin P.n) (ZMod P.p))) :
    Prop where
  field : IsField Fd
  E : Subalgebra.toSubmodule Fd = (gfI P).E
  wf : ∀ A ∈ P.bF, WellFormedMat P.p 1 P.n P.n A
  pos : 0 < P.n
  budget : P.p ^ P.n ≤ P.budget
  two : P.n < 2 * P.need
  le : P.need ≤ P.n

/-- **The hypotheses on the listed operators**: `O` is `F_p`-linear and the listed operator of the
unit vector `e_t` decodes to `O(e_t)`. -/
structure OpHyp (P : FSIn) (os : List FMat)
    (O : (Fin P.d0 → ZMod P.p) → Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) : Prop where
  add : ∀ u v, O (u + v) = O u + O v
  smul : ∀ (a : ZMod P.p) v, O (a • v) = a • O v
  dec : ∀ i (hi : i < P.d0), decMat (decFp P.p) P.n P.n (os.getD i []) = O (Pi.single ⟨i, hi⟩ 1)

variable {P : FSIn} [hp : Fact P.p.Prime]
  {Fd : Subalgebra (ZMod P.p) (Matrix (Fin P.n) (Fin P.n) (ZMod P.p))}

theorem OpHyp.zero {os : List FMat} {O : (Fin P.d0 → ZMod P.p) → Matrix (Fin P.n) (Fin P.n) (ZMod P.p)}
    (h : OpHyp P os O) : O 0 = 0 := by
  have := h.smul 0 0
  simpa using this

theorem FdHyp.mem_iff (hH : FdHyp P Fd) (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) :
    x ∈ Fd ↔ x ∈ Submodule.span (ZMod P.p)
      {M | ∃ N ∈ P.bF, decMat (decFp P.p) P.n P.n N = M} := by
  rw [← Subalgebra.mem_toSubmodule, hH.E]
  rfl

theorem FdHyp.bF_mem (hH : FdHyp P Fd) (l : ℕ) :
    decMat (decFp P.p) P.n P.n (P.bF.getD l []) ∈ Fd := by
  by_cases hl : l < P.bF.length
  · rw [hH.mem_iff]
    exact Submodule.subset_span ⟨_, GroupIso.W15T23.getD_mem' hl, rfl⟩
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hl), dec_nil]
    exact Fd.zero_mem

theorem FdHyp.need_pos {P : FSIn}
    {Fd : Subalgebra (ZMod P.p) (Matrix (Fin P.n) (Fin P.n) (ZMod P.p))} (hH : FdHyp P Fd) :
    0 < P.need := by
  have := hH.two; have := hH.pos; omega

theorem gfI_valid (hH : FdHyp P Fd) : (gfI P).Valid := by
  have hB := hH.E
  refine ⟨hp.out, hH.wf, ?_, ?_, ?_⟩
  · rw [← hB]; exact Subalgebra.one_mem _
  · intro x hx y hy
    rw [← hB] at hx hy ⊢
    exact Subalgebra.mul_mem _ hx hy
  · exact le_trans (Nat.le_self_pow (by have := hH.pos; omega) _) hH.budget

/-! ### Selecting the first factor of `𝔽` -/

theorem gjF_spec (P : FSIn) :
    (gjF P < (gqF P).1.length → (gqF P).1.getD (gjF P) 0 = 1) ∧
    ((∃ j < (gqF P).1.length, (gqF P).1.getD j 0 = 1) → gjF P < (gqF P).1.length) := by
  unfold gjF
  set L := (List.range (gqF P).1.length).filter fun j => ((gqF P).1.getD j 0 == 1)
  constructor
  · intro h
    cases hL : L with
    | nil => rw [hL] at h; simp at h
    | cons j l =>
      have hj : j ∈ L := by rw [hL]; exact List.mem_cons_self
      simp only [L, List.mem_filter, List.mem_range, beq_iff_eq] at hj
      simpa using hj.2
  · rintro ⟨j, hj, h1⟩
    cases hL : L with
    | nil =>
      have h1' : (gqF P).1[j]'hj = 1 := by rw [← List.getD_eq_getElem _ 0 hj]; exact h1
      have : j ∈ L := by simp [L, hj, h1']
      rw [hL] at this; simp at this
    | cons k l =>
      have hk : k ∈ L := by rw [hL]; exact List.mem_cons_self
      simp only [L, List.mem_filter, List.mem_range] at hk
      simpa using hk.1

/-- **The field quotient of `𝔽`** (the first factor of `struct:algebra`). -/
theorem gF_data (hH : FdHyp P Fd) :
    gjF P < (gqF P).1.length ∧ (FP P.p ((gqF P).2.1.getD (gjF P) [])).Valid ∧
      (FP P.p ((gqF P).2.1.getD (gjF P) [])).deg ≤ P.n ∧
      ∃ f : Fd →+* (FP P.p ((gqF P).2.1.getD (gjF P) [])).K,
        ∀ i < P.bF.length, ∀ x : Fd,
          (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) =
            decMat (decFp P.p) P.n P.n (P.bF.getD i []) →
          f x = (FP P.p ((gqF P).2.1.getD (gjF P) [])).dec (entL (gqF P) i (gjF P)) := by
  have hB := hH.E
  have hvalid := gfI_valid hH
  have hQ : (gfI P).QuotSpec (gqF P) :=
    (Classical.choose_spec GroupIso.Cited.ron90_quotient).2 _ hvalid
  have hFd := hH.field
  have hpos := hH.pos
  obtain ⟨ht, ha0⟩ := first_factor hQ hvalid.2.2.1 hpos (fun x hx y hy => by
    rw [← hB] at hx hy
    exact congrArg Subtype.val (hFd.mul_comm ⟨x, hx⟩ ⟨y, hy⟩))
  have hjF : gjF P < (gqF P).1.length := (gjF_spec P).2 ⟨0, ht, ha0⟩
  have ha : (gqF P).a ⟨gjF P, hjF⟩ = 1 := (gjF_spec P).1 hjF
  obtain ⟨-, -, hval, -, -, -⟩ := id hQ
  have hF : (FP P.p ((gqF P).2.1.getD (gjF P) [])).Valid := hval ⟨gjF P, hjF⟩
  obtain ⟨f, hf, hsurj, -⟩ := exists_facH hB hQ ⟨gjF P, hjF⟩ ha
  have : Fact (Irreducible (FP P.p ((gqF P).2.1.getD (gjF P) [])).toPoly) :=
    ⟨hF.irreducible⟩
  have : Fact (FP P.p ((gqF P).2.1.getD (gjF P) [])).p.Prime := hp
  have := finite_K _ hF
  let f' : Fd →+* (FP P.p ((gqF P).2.1.getD (gjF P) [])).K := f
  refine ⟨hjF, hF, ?_, f', fun i hi x hx => facH_basis hf ⟨i, hi⟩ x hx⟩
  have hann : annKer Fd f' ≠ ⊥ := by
    rw [annKer_eq_top f' fun x hx => eq_zero_of_isField hFd f' x hx]
    intro h
    have : (Pi.single ⟨0, hpos⟩ 1 : Fin P.n → ZMod P.p) ∈
        (⊥ : Submodule (ZMod P.p) (Fin P.n → ZMod P.p)) := by
      rw [← h]; trivial
    rw [Submodule.mem_bot] at this
    have := congrFun this ⟨0, hpos⟩
    simp at this
  have h1 := finrank_le_of_annKer f' hsurj hann
  rwa [finrank_K _ hF] at h1

/-! ### The listed algebras -/

section Alg

variable {O : (Fin P.d0 → ZMod P.p) → Matrix (Fin P.n) (Fin P.n) (ZMod P.p)}

/-- **`gbX` spans the algebra of the triple `T = (T₀, T₁, 0)`** whose operators are listed in `S`. -/
theorem gbX_E (hH : FdHyp P Fd) (hO0 : O 0 = 0) (S : FMat × FMat) (T : Fin 3 → Fin P.d0 → ZMod P.p)
    (h0 : decMat (decFp P.p) P.n P.n S.1 = O (T 0)) (h1 : decMat (decFp P.p) P.n P.n S.2 = O (T 1))
    (h2 : T 2 = 0) :
    Subalgebra.toSubmodule (bAlg Fd O T) = (gbI P S).E := by
  have hE := hH.mem_iff
  have heq : bAlg Fd O T = Algebra.adjoin (ZMod P.p)
      {x | ∃ G ∈ P.bF ++ [S.1, S.2, []], decMat (decFp P.p) P.n P.n G = x} := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨i, rfl⟩)
      · have hx' := (hE x).1 hx
        refine (Subalgebra.mem_toSubmodule _).1
          ((Submodule.span_le.2 ?_ : _ ≤ Subalgebra.toSubmodule _) hx')
        rintro _ ⟨N, hN, rfl⟩
        exact Algebra.subset_adjoin ⟨N, List.mem_append_left _ hN, rfl⟩
      · refine Algebra.subset_adjoin ?_
        fin_cases i
        · exact ⟨S.1, by simp, h0⟩
        · exact ⟨S.2, by simp, h1⟩
        · exact ⟨[], by simp, by
            show _ = O (T 2)
            rw [dec_nil, h2, hO0]⟩
    · refine Algebra.adjoin_le ?_
      rintro x ⟨G, hG, rfl⟩
      rcases List.mem_append.1 hG with hG | hG
      · exact Algebra.subset_adjoin (Or.inl ((hE _).2 (Submodule.subset_span ⟨G, hG, rfl⟩)))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
        rcases hG with rfl | rfl | rfl
        · exact Algebra.subset_adjoin (Or.inr ⟨0, h0.symm⟩)
        · exact Algebra.subset_adjoin (Or.inr ⟨1, h1.symm⟩)
        · rw [dec_nil]; exact Subalgebra.zero_mem _
  rw [heq]
  exact (span_envBasis _).symm

/-- **The listed algebra is a valid instance of `struct:algebra`.** -/
theorem gbX_valid (hH : FdHyp P Fd) (hO0 : O 0 = 0) (S : FMat × FMat)
    (T : Fin 3 → Fin P.d0 → ZMod P.p)
    (h0 : decMat (decFp P.p) P.n P.n S.1 = O (T 0)) (h1 : decMat (decFp P.p) P.n P.n S.2 = O (T 1))
    (h2 : T 2 = 0) : (gbI P S).Valid := by
  have hB := gbX_E hH hO0 S T h0 h1 h2
  refine ⟨(Fact.out : P.p.Prime), envBasis_wellFormed _, ?_, ?_, ?_⟩
  · rw [← hB]; exact Subalgebra.one_mem _
  · intro x hx y hy
    rw [← hB] at hx hy ⊢
    exact Subalgebra.mul_mem _ hx hy
  · exact le_trans (Nat.le_self_pow (by have := hH.pos; omega) _) hH.budget

/-- **The selected factor of `𝓑_T`.** -/
theorem gS_data (hH : FdHyp P Fd) (hO0 : O 0 = 0) (S : FMat × FMat)
    (T : Fin 3 → Fin P.d0 → ZMod P.p)
    (h0 : decMat (decFp P.p) P.n P.n S.1 = O (T 0)) (h1 : decMat (decFp P.p) P.n P.n S.2 = O (T 1))
    (h2 : T 2 = 0) :
    (gjX P S < (gqX P S).1.length →
      (FP P.p (ggX P S)).Valid ∧ (FP P.p (ggX P S)).deg ≤ P.n ∧
      ∃ f : bAlg Fd O T →+* (FP P.p (ggX P S)).K,
        Function.Surjective f ∧
        P.need ≤ finrank (ZMod P.p) (annKer (bAlg Fd O T) f) ∧
        ∀ (M : FMat) (x : bAlg Fd O T),
          (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) = decMat (decFp P.p) P.n P.n M →
          (FP P.p (ggX P S)).dec (piE P.p P.n (gbX P S) (gqX P S) (gjX P S) M) = f x) ∧
    ((∃ (L : Type) (_ : Field L) (φ : bAlg Fd O T →+* L),
        P.need ≤ finrank (ZMod P.p) (annKer (bAlg Fd O T) φ)) →
      gjX P S < (gqX P S).1.length) ∧
    (¬ gjX P S < (gqX P S).1.length → ggX P S = []) := by
  have hB := gbX_E hH hO0 S T h0 h1 h2
  have hvalid := gbX_valid hH hO0 S T h0 h1 h2
  have hQ : (gbI P S).QuotSpec (gqX P S) :=
    (Classical.choose_spec GroupIso.Cited.ron90_quotient).2 _ hvalid
  obtain ⟨hlen, -, hval, hlen2, hwf, -⟩ := id hQ
  refine ⟨fun hj => ?_, fun hex => ?_, fun hj => ?_⟩
  · obtain ⟨ha, hann⟩ := (selJ_spec _ _ _ _ _).1 hj
    set jj : Fin (gqX P S).t := ⟨gjX P S, hj⟩
    have ha' : (gqX P S).a jj = 1 := ha
    have hF : (FP P.p (ggX P S)).Valid := hval jj
    obtain ⟨f, hf, hsurj, hannf⟩ := exists_facH hB hQ jj ha
    have : Fact (Irreducible (FP P.p (ggX P S)).toPoly) := ⟨hF.irreducible⟩
    have : Fact (FP P.p (ggX P S)).p.Prime := hp
    have := finite_K _ hF
    let f' : bAlg Fd O T →+* (FP P.p (ggX P S)).K := f
    have hc : P.need ≤ finrank (ZMod P.p) (annKer (bAlg Fd O T) f') := by
      have e : annKer _ f' = annC (gbI P S) (gqX P S) jj ha := hannf
      rw [e, finrank_annC hQ jj ha]
      exact hann
    have hc0 : 0 < P.need := hH.need_pos
    refine ⟨hF, ?_, f', hsurj, hc, fun M x hx => ?_⟩
    · have hne : annKer (bAlg Fd O T) f' ≠ ⊥ := by
        intro h
        rw [h, finrank_bot] at hc
        omega
      have h1 := finrank_le_of_annKer f' hsurj hne
      rwa [finrank_K _ hF] at h1
    · -- the value at a listed matrix
      have hxE : (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) ∈ (gbI P S).E := by
        rw [← hB]; exact x.2
      obtain ⟨c0, hc0'⟩ := (mem_E_iff _).1 hxE
      have hco := GroupIso.W18FMaps.coordL_spec (p := P.p) P.n (gbX P S) M ⟨c0, hc0'.trans hx⟩
      have hfx := hf _ x (hx.trans hco.symm)
      show _ = f x
      rw [hfx, piE]
      have hlenE : ∀ i < ((List.range (gbX P S).length).map fun i =>
          entL (gqX P S) i (gjX P S)).length,
          ((((List.range (gbX P S).length).map fun i =>
            entL (gqX P S) i (gjX P S))).getD i []).length ≤
              degL (gqX P S) (gjX P S) := by
        intro i hi
        rw [List.length_map, List.length_range] at hi
        rw [getD_map_range _ _ _ hi]
        have hw := hwf i (by rw [hlen2]; exact hi) jj
        have hrow : (((gqX P S).2.2.getD i []).getD (gjX P S) []).getD 0 [] ∈
            ((gqX P S).2.2.getD i []).getD (gjX P S) [] :=
          GroupIso.W15T23.getD_mem' (by rw [hw.1, ha']; omega)
        have hr := hw.2 _ hrow
        have hent : entL (gqX P S) i (gjX P S) ∈
            (((gqX P S).2.2.getD i []).getD (gjX P S) []).getD 0 [] :=
          GroupIso.W15T23.getD_mem' (by rw [hr.1, ha']; omega)
        exact (hr.2 _ hent).1.le
      rw [dec_combE hF _ _ _ hlenE, List.length_map, List.length_range,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [getD_map_range _ _ _ i.2, nsmul_eq_mul]
      congr 1
      show ((GroupIso.GroupIsoSec.ModAlg.velt
        (GroupIso.W18FMaps.coordL P.p P.n (gbX P S) M) i : ℕ) :
        (FP P.p (ggX P S)).K) = ((decFp P.p _ : ZMod P.p).val : _)
      rw [decFp, ZMod.val_natCast]
      exact (GroupIso.FqLA.natCast_mod_p (F := FP P.p (ggX P S)) _).symm
  · have key := exists_field_quot_iff hB hQ P.need
    obtain ⟨jj, ha, hc⟩ := key.1 hex
    refine (selJ_spec _ _ _ _ _).2 ⟨jj, jj.2, ha, ?_⟩
    rw [← finrank_annC hQ jj ha]
    exact hc
  · unfold ggX
    rw [List.getD_eq_default]
    rw [hlen]
    exact Nat.le_of_not_lt hj

end Alg

/-! ### The tests -/

section Test

variable {O : (Fin P.d0 → ZMod P.p) → Matrix (Fin P.n) (Fin P.n) (ZMod P.p)}

/-- Two ring maps from `𝔽` agreeing on the listed basis agree. -/
theorem gFd_hom_ext (hH : FdHyp P Fd) {K' : Type*} [Ring K'] [Module (ZMod P.p) K']
    (φ ψ : Fd →+* K')
    (h : ∀ l < P.bF.length, ∀ x : Fd,
      (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) = decMat (decFp P.p) P.n P.n (P.bF.getD l []) →
      φ x = ψ x) : φ = ψ := by
  refine RingHom.ext fun ⟨x, hx⟩ => ?_
  have hx' := (hH.mem_iff x).1 hx
  have key : ∀ x (hx' : x ∈ Submodule.span (ZMod P.p)
      {M | ∃ N ∈ P.bF, decMat (decFp P.p) P.n P.n N = M})
      (hx : x ∈ Fd), φ ⟨x, hx⟩ = ψ ⟨x, hx⟩ := by
    intro x hx'
    induction hx' using Submodule.span_induction with
    | mem x hm =>
      intro hx
      obtain ⟨N, hN, rfl⟩ := hm
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hN
      exact h l hl _ (by rw [List.getD_eq_getElem _ _ hl])
    | zero => intro hx; exact (map_zero φ).trans (map_zero ψ).symm
    | add x z hx1 hz1 ihx ihz =>
      intro hx
      have mx : x ∈ Fd := (hH.mem_iff x).2 hx1
      have mz : z ∈ Fd := (hH.mem_iff z).2 hz1
      have e : (⟨x + z, hx⟩ : Fd) = ⟨x, mx⟩ + ⟨z, mz⟩ := rfl
      rw [e, map_add, map_add, ihx mx, ihz mz]
    | smul c x hx1 ihx =>
      intro hx
      have mx : x ∈ Fd := (hH.mem_iff x).2 hx1
      have e : (⟨c • x, hx⟩ : Fd) = c • ⟨x, mx⟩ := rfl
      rw [e, ringHom_zsmul', ringHom_zsmul', ihx mx]
  exact key x hx' hx

/-- **Soundness and completeness of the embedding tests** for the listed algebra of a triple
`T = (T₀, T₁, 0)` with a selected factor and a recorded root `r` of its polynomial in `𝕂`. -/
theorem gtest_spec (hH : FdHyp P Fd) (hO0 : O 0 = 0) (S : FMat × FMat)
    (T : Fin 3 → Fin P.d0 → ZMod P.p)
    (h0 : decMat (decFp P.p) P.n P.n S.1 = O (T 0)) (h1 : decMat (decFp P.p) P.n P.n S.2 = O (T 1))
    (h2 : T 2 = 0) (t : ℕ) (hKv : (FP P.p (gkData P).1).Valid)
    [Fact (Irreducible (FP P.p (gkData P).1).toPoly)] [Finite (FP P.p (gkData P).1).K]
    (hj : gjX P S < (gqX P S).1.length)
    (hrt : evalR (ggX P S) ((FP P.p (gkData P).1).dec (grootL P t)) = 0)
    (ε : Fd →+* (FP P.p (gkData P).1).K)
    (hε : ∀ l < P.bF.length, ∀ x : Fd,
      (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) = decMat (decFp P.p) P.n P.n (P.bF.getD l []) →
      ε x = (FP P.p (gkData P).1).dec (gepsE P l)) :
    (∀ y ∈ gcandY P S t, gextOK P S y = true →
      ∃ ψ : bAlg Fd O T →+* (FP P.p (gkData P).1).K,
        Good (K := (FP P.p (gkData P).1).K) Fd O P.need ε T ψ ∧
        ∀ (M : FMat) (x : bAlg Fd O T),
          (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) = decMat (decFp P.p) P.n P.n M →
          (FP P.p (gkData P).1).dec (gvalE P S y M) = ψ x) ∧
    (∀ ψ : bAlg Fd O T →+* (FP P.p (gkData P).1).K,
      Good (K := (FP P.p (gkData P).1).K) Fd O P.need ε T ψ →
      ∃ y ∈ gcandY P S t, gextOK P S y = true ∧
        ∀ (M : FMat) (x : bAlg Fd O T),
          (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) = decMat (decFp P.p) P.n P.n M →
          (FP P.p (gkData P).1).dec (gvalE P S y M) = ψ x) := by
  obtain ⟨hFS, -, f, hsurj, hc, hpiE⟩ := (gS_data hH hO0 S T h0 h1 h2).1 hj
  have : Fact (Irreducible (FP P.p (ggX P S)).toPoly) := ⟨hFS.irreducible⟩
  have : Fact (FP P.p (ggX P S)).p.Prime := hp
  have := finite_K _ hFS
  have hc2 : P.n < 2 * P.need := hH.two
  -- the embeddings at the roots
  let ψy : ∀ y : FElt, evalR (ggX P S) ((FP P.p (gkData P).1).dec y) = 0 →
      (bAlg Fd O T) →+* (FP P.p (gkData P).1).K := fun y hy =>
    (tauY (F := FP P.p (ggX P S)) (algebraMap (ZMod P.p) (FP P.p (gkData P).1).K)
      ((FP P.p (gkData P).1).dec y) hy).comp f
  have hval : ∀ y hy (M : FMat) (x : (bAlg Fd O T)),
      (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) = decMat (decFp P.p) P.n P.n M →
        (FP P.p (gkData P).1).dec (gvalE P S y M) = ψy y hy x := by
    intro y hy M x hx
    have e : ψy y hy x = tauY (F := FP P.p (ggX P S))
      (algebraMap (ZMod P.p) (FP P.p (gkData P).1).K) ((FP P.p (gkData P).1).dec y) hy (f x) := rfl
    rw [e, ← hpiE M x hx, tauY_dec, gvalE, gkPres_eq, dec_evalE hKv]
  have hann : ∀ y hy, annKer (bAlg Fd O T) (ψy y hy) = annKer (bAlg Fd O T) f := fun y hy =>
    annKer_comp_inj f (tauY (F := FP P.p (ggX P S))
      (algebraMap (ZMod P.p) (FP P.p (gkData P).1).K) _ hy) (RingHom.injective _)
  -- the candidates are roots
  have hcand : ∀ y ∈ gcandY P S t, evalR (ggX P S) ((FP P.p (gkData P).1).dec y) = 0 := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    rw [gkPres_eq, dec_frobIt hKv, ← frobK_pow_apply (p := P.p) (FP P.p (gkData P).1).K]
    have h2 : evalR (ggX P S) ((GroupIso.W17FMaps.frobK (p := P.p)
        (FP P.p (gkData P).1).K ^ k) ((FP P.p (gkData P).1).dec (grootL P t))) =
        (GroupIso.W17FMaps.frobK (p := P.p) (FP P.p (gkData P).1).K ^ k)
          (evalR (ggX P S) ((FP P.p (gkData P).1).dec (grootL P t))) :=
      (evalR_map (GroupIso.W17FMaps.frobK (p := P.p)
        (FP P.p (gkData P).1).K ^ k).toRingEquiv.toRingHom _ _).symm
    rw [h2, hrt, map_zero]
  -- the extension test
  have hext : ∀ y hy, gextOK P S y = true ↔
      ∀ (x : (bAlg Fd O T)) (hx : (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) ∈ Fd),
        ψy y hy x = ε ⟨x, hx⟩ := by
    intro y hy
    rw [gextOK, List.all_eq_true]
    constructor
    · intro h x hx
      have heq : (ψy y hy).comp (Subalgebra.inclusion (fd_le_bAlg (O := O) T)).toRingHom = ε := by
        refine gFd_hom_ext hH _ _ fun l hl z hz => ?_
        have h1 := h l (List.mem_range.2 hl)
        rw [beq_iff_eq] at h1
        have hz' : (z : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) ∈ (bAlg Fd O T) :=
          fd_le_bAlg T z.2
        rw [hε l hl z hz, ← h1]
        exact (hval y hy _ ⟨z, hz'⟩ hz).symm
      exact congrArg (fun φ => φ ⟨x, hx⟩) heq
    · intro h l hl
      rw [List.mem_range] at hl
      rw [beq_iff_eq]
      have hb := hH.bF_mem l
      refine eq_of_dec_eq hKv (rd_evalE hKv _ _) (rd_evalE hKv _ _) ?_
      rw [hval y hy _ ⟨_, fd_le_bAlg T hb⟩ rfl, h _ hb, hε l hl ⟨_, hb⟩ rfl]
  refine ⟨fun y hy hok => ⟨ψy y (hcand y hy), ⟨(hext y (hcand y hy)).1 hok, ?_⟩,
    hval y (hcand y hy)⟩, fun ψ ⟨hψF, hψA⟩ => ?_⟩
  · rw [hann]; exact hc
  -- completeness
  have hker : ∀ x, f x = 0 → ψ x = 0 := fun x hx =>
    GroupIso.W17FMaps.ker_eq_of_large f ψ hc2 hc hψA x hx
  let τ : (FP P.p (ggX P S)).K →+* (FP P.p (gkData P).1).K :=
    f.liftOfSurjective hsurj ⟨ψ, fun x hx => by
      rw [RingHom.mem_ker] at hx ⊢; exact hker x hx⟩
  have hτ : ∀ x, τ (f x) = ψ x := fun x => RingHom.liftOfSurjective_comp_apply f hsurj _ x
  let τr := tauY (F := FP P.p (ggX P S)) (algebraMap (ZMod P.p) (FP P.p (gkData P).1).K)
    ((FP P.p (gkData P).1).dec (grootL P t)) hrt
  obtain ⟨a, ha⟩ := GroupIso.W17FMaps.exists_frob_of_ker (p := P.p) τr τ fun b hb => by
    rw [(map_eq_zero_iff τr τr.injective).1 hb, map_zero]
  set dg := (FP P.p (ggX P S)).deg
  have hdg : 0 < dg := hFS.deg_pos
  -- the generator of `K_S` is fixed by `p^dg`
  have hroot : (AdjoinRoot.root (FP P.p (ggX P S)).toPoly) ^ (P.p ^ dg) =
      AdjoinRoot.root (FP P.p (ggX P S)).toPoly := by
    have : Fintype (FP P.p (ggX P S)).K := Fintype.ofFinite _
    have hcard : Fintype.card (FP P.p (ggX P S)).K = P.p ^ dg := by
      rw [← FiniteField.pow_finrank_eq_card P.p, finrank_K _ hFS]
    rw [← hcard]; exact FiniteField.pow_card _
  set k := a % dg
  have hk : k < dg := Nat.mod_lt _ hdg
  have hτroot : τ (AdjoinRoot.root (FP P.p (ggX P S)).toPoly) =
      (FP P.p (gkData P).1).dec (frobIt (FP P.p (gkData P).1) k (grootL P t)) := by
    rw [ha, frobK_pow_apply, dec_frobIt hKv]
    show τr _ ^ _ = _
    rw [tauY_root]
    have hrr : (FP P.p (gkData P).1).dec (grootL P t) ^ (P.p ^ dg) =
        (FP P.p (gkData P).1).dec (grootL P t) := by
      rw [← tauY_root (F := FP P.p (ggX P S)) (algebraMap (ZMod P.p) (FP P.p (gkData P).1).K)
        ((FP P.p (gkData P).1).dec (grootL P t)) hrt, ← map_pow, hroot]
    have hiter : ∀ q : ℕ, (FP P.p (gkData P).1).dec (grootL P t) ^ (P.p ^ (dg * q)) =
        (FP P.p (gkData P).1).dec (grootL P t) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hrr]
    conv_lhs => rw [← Nat.div_add_mod a dg, pow_add, pow_mul, hiter]
  have hmem : frobIt (FP P.p (gkData P).1) k (grootL P t) ∈ gcandY P S t :=
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  have hyr := hcand _ hmem
  have hψeq : ψy _ hyr = ψ := by
    refine RingHom.ext fun x => ?_
    have e : ψy _ hyr x = tauY (F := FP P.p (ggX P S))
        (algebraMap (ZMod P.p) (FP P.p (gkData P).1).K) _ hyr (f x) := rfl
    rw [← hτ, e]
    obtain ⟨hy', hτeq⟩ := eq_tauY τ
    have hi : algebraMap (ZMod P.p) (FP P.p (gkData P).1).K =
        τ.comp (algebraMap (ZMod P.p) (FP P.p (ggX P S)).K) := Subsingleton.elim _ _
    rw [tauY_congr (h' := hy') hi hτroot.symm]
    exact (congrArg (fun φ => φ (f x)) hτeq).symm
  refine ⟨_, hmem, (hext _ hyr).2 fun x hx => by rw [hψeq]; exact hψF x hx, fun M x hx => ?_⟩
  rw [hval _ hyr M x hx, hψeq]

end Test

end GroupIso.W19FSys
