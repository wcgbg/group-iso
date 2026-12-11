import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Call
import Mathlib.RingTheory.LittleWedderburn

/-!
# The field quotients of `𝔽` and of the listed algebras at a call

At an input of the tensor reductions with the same type:

* `endD_isField`: `𝔽 = End_D(A₂)` is a field (Schur's lemma and Wedderburn's little theorem);
* `F_data`: the first factor of `𝔽` from `struct:algebra` is an isomorphic field `K_𝔽`, of degree at
  most `dim A₂`, with the listed images of the basis `bF`;
* `S_data`: the selected factor of `𝓑_S` (when it exists) is a field quotient `f_S : 𝓑_S → K_S` with
  a large annihilator, of degree at most `dim A₂` (`tensor:compatible-field-quotients`), whose value at a listed
  matrix is computed by `piE`; it exists when `𝓑_S` passes the test of Step T2, and otherwise the
  listed polynomial is empty.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W12Glue (TIn)
open GroupIso.W13T (sameType)
open GroupIso.W14T23 (endD fDeg aDim rDef annKer)
open GroupIso.W15T23 (needL entL degL annDim annC mem_E_iff finrank_annC exists_field_quot_iff
  finrank_spanM mem_endD_iff fdegL)
open GroupIso.W17FMaps (bAlg)
open GroupIso.FqLA (getD_map_range)

variable {R : TRoot} {C : ℕ} {g : CallSt} [hp : Fact (pOf g).Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}

/-- **`𝔽 = End_D(A₂)` is a field**: a finite ring in which every nonzero element is invertible
(Schur's lemma, `W17FMaps.endD_inv`). -/
theorem endD_isField (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) : IsField (endD g ρ C) := by
  set E := endD g ρ C
  have hD := W17FMaps.irredD_of_tIn hT hC hρ
  have hpos := hT.pos 1 (by norm_num)
  have : Nontrivial E := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h1 : ((1 : E) : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) = 0 := by
      rw [← h]; rfl
    have := congrFun (congrFun h1 ⟨0, hpos⟩) ⟨0, hpos⟩
    simp at this
  let _ : DivisionRing E := DivisionRing.ofIsUnitOrEqZero fun x => by
    by_cases hx : x = 0
    · exact Or.inr hx
    · left
      have hx0 : (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) ≠ 0 := fun e =>
        hx (Subtype.ext e)
      obtain ⟨h1, h2, hm⟩ := W17FMaps.endD_inv hD x.2 hx0
      exact ⟨⟨x, ⟨_, hm⟩, Subtype.ext h1, Subtype.ext h2⟩, rfl⟩
  exact (littleWedderburn E).toIsField

theorem finrank_K (F : FieldPres) (hF : F.Valid) [Fact F.p.Prime] :
    finrank (ZMod F.p) F.K = F.deg := by
  rw [Module.finrank_eq_card_basis (FqLA.powBasis hF), Fintype.card_fin]

theorem finite_K (F : FieldPres) (hF : F.Valid) [Fact F.p.Prime] : Finite F.K := by
  have : Module.Finite (ZMod F.p) F.K := Module.Finite.of_basis (FqLA.powBasis hF)
  exact Module.finite_of_finite (ZMod F.p)

/-- The algebra `𝔽` as an instance of `struct:algebra` (basis `bF`). -/
noncomputable abbrev fI (C : ℕ) (I : QTMTInst) : AlgInst :=
  ⟨I.field.p, I.d 1, W17FMaps.bF C I, I.budget⟩

theorem fI_E (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) :
    Subalgebra.toSubmodule (endD g ρ C) = (fI C g.1).E := by
  rw [← W17FMaps.span_bm hT hC hρ]
  unfold AlgInst.E
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨(W17FMaps.bF C g.1).getD i [], ?_, W17FMaps.getD_bF i⟩
    rw [List.getD_eq_getElem _ _ (by simp [W17FMaps.bF])]
    exact List.getElem_mem _
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hA
    have hk' : k < (W17FMaps.sbL C g.1).length := by simpa [W17FMaps.bF] using hk
    refine ⟨⟨k, hk'⟩, ?_⟩
    rw [← W17FMaps.getD_bF, List.getD_eq_getElem _ _ hk]
    rfl

theorem fI_valid (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) : (fI C g.1).Valid := by
  have hB := fI_E hT hC hρ
  refine ⟨hp.out, fun A hA => ?_, ?_, ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hA
    refine ⟨by simp [GroupIso.ThreeTensor.Alg2.unflatM], fun r hr => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
    refine ⟨rfl, fun a ha => ?_⟩
    rw [List.mem_singleton] at ha
    rw [ha, GroupIso.GroupIsoSec.CohomAlg2.md, ite_eq_left hp.out.pos]
    exact Nat.mod_lt _ hp.out.pos
  · rw [← hB]; exact Subalgebra.one_mem _
  · intro x hx y hy
    rw [← hB] at hx hy ⊢
    exact Subalgebra.mul_mem _ hx hy
  · have hb := GroupIso.W4Deep.pd_le_budget hT.tinv (i := 0) (by norm_num)
    have h0 := hT.pos 0 (by norm_num)
    exact le_trans (Nat.le_self_pow (by omega) _) hb

/-- **The field quotient of `𝔽`** (the first factor of `struct:algebra`). -/
theorem F_data (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) :
    jF C g.1 < (qF C g.1).1.length ∧ (FP (pOf g) ((qF C g.1).2.1.getD (jF C g.1) [])).Valid ∧
      (FP (pOf g) ((qF C g.1).2.1.getD (jF C g.1) [])).deg ≤ g.1.d 1 ∧
      ∃ f : endD g ρ C →+* (FP (pOf g) ((qF C g.1).2.1.getD (jF C g.1) [])).K,
        ∀ i < (W17FMaps.bF C g.1).length, ∀ x : endD g ρ C,
          (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) =
            decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) ((W17FMaps.bF C g.1).getD i []) →
          f x = (FP (pOf g) ((qF C g.1).2.1.getD (jF C g.1) [])).dec
            (entL (qF C g.1) i (jF C g.1)) := by
  have hB := fI_E hT hC hρ
  have hvalid := fI_valid hT hC hρ
  have hQ : (fI C g.1).QuotSpec (qF C g.1) :=
    (Classical.choose_spec GroupIso.Cited.ron90_quotient).2 _ hvalid
  have hFd := endD_isField hT hC hρ
  have hpos := hT.pos 1 (by norm_num)
  obtain ⟨ht, ha0⟩ := first_factor hQ hvalid.2.2.1 hpos (fun x hx y hy => by
    rw [← hB] at hx hy
    exact congrArg Subtype.val (hFd.mul_comm ⟨x, hx⟩ ⟨y, hy⟩))
  have hjF : jF C g.1 < (qF C g.1).1.length := (jF_spec C g.1).2 ⟨0, ht, ha0⟩
  have ha : (qF C g.1).a ⟨jF C g.1, hjF⟩ = 1 := (jF_spec C g.1).1 hjF
  obtain ⟨-, -, hval, -, -, -⟩ := id hQ
  have hF : (FP (pOf g) ((qF C g.1).2.1.getD (jF C g.1) [])).Valid := hval ⟨jF C g.1, hjF⟩
  obtain ⟨f, hf, hsurj, -⟩ := exists_facH hB hQ ⟨jF C g.1, hjF⟩ ha
  have : Fact (Irreducible (FP (pOf g) ((qF C g.1).2.1.getD (jF C g.1) [])).toPoly) :=
    ⟨hF.irreducible⟩
  have : Fact (FP (pOf g) ((qF C g.1).2.1.getD (jF C g.1) [])).p.Prime := hp
  have := finite_K _ hF
  let f' : endD g ρ C →+* (FP (pOf g) ((qF C g.1).2.1.getD (jF C g.1) [])).K := f
  refine ⟨hjF, hF, ?_, f', fun i hi x hx => facH_basis hf ⟨i, hi⟩ x hx⟩
  have hann : annKer (endD g ρ C) f' ≠ ⊥ := by
    rw [annKer_eq_top f' fun x hx => eq_zero_of_isField hFd f' x hx]
    intro h
    have : (Pi.single ⟨0, hpos⟩ 1 : Fin (g.1.d 1) → ZMod (pOf g)) ∈
        (⊥ : Submodule (ZMod (pOf g)) (Fin (g.1.d 1) → ZMod (pOf g))) := by
      rw [← h]; trivial
    rw [Submodule.mem_bot] at this
    have := congrFun this ⟨0, hpos⟩
    simp at this
  have h1 := finrank_le_of_annKer f' hsurj hann
  rwa [finrank_K _ hF] at h1

/-- `need = f (a - r)` is the threshold `c` of Step T2. -/
theorem needL_eq (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) :
    needL C g.1 = fDeg g ρ C * (aDim g ρ C - rDef g ρ C) := by
  have hE : Subalgebra.toSubmodule (endD g ρ C) = Submodule.span (ZMod (pOf g))
      {M | ∃ N ∈ GroupIso.W15T23.fBL C g.1, decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) N = M} :=
    Submodule.ext fun X => mem_endD_iff hT.tinv hC hρ (hT.irr 1 (by norm_num)) X
  have hfd : fDeg g ρ C = fdegL C g.1 := by
    rw [fDeg, ← Subalgebra.finrank_toSubmodule, fdegL, hE, finrank_spanM]
  rw [needL, rDef, aDim, hfd]

/-- **The selected factor of `𝓑_S`.** -/
theorem S_data (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) (hs : sameType C g.1 ≠ none) (X : FVec)
    (S : FVec × FVec) :
    (jX C g.1 X S < (qX C g.1 X S).1.length →
      (FP (pOf g) (gX C g.1 X S)).Valid ∧ (FP (pOf g) (gX C g.1 X S)).deg ≤ g.1.d 1 ∧
      ∃ f : bAlg (endD g ρ C) (opF C g X) (trD g S) →+* (FP (pOf g) (gX C g.1 X S)).K,
        Function.Surjective f ∧
        fDeg g ρ C * (aDim g ρ C - rDef g ρ C) ≤
          finrank (ZMod (pOf g)) (annKer (bAlg (endD g ρ C) (opF C g X) (trD g S)) f) ∧
        ∀ (M : FMat) (x : bAlg (endD g ρ C) (opF C g X) (trD g S)),
          (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) =
            decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) M →
          (FP (pOf g) (gX C g.1 X S)).dec
            (piE (pOf g) (g.1.d 1) (bX C g.1 X S) (qX C g.1 X S) (jX C g.1 X S) M) = f x) ∧
    ((∃ (L : Type) (_ : Field L) (φ : bAlg (endD g ρ C) (opF C g X) (trD g S) →+* L),
        fDeg g ρ C * (aDim g ρ C - rDef g ρ C) ≤
          finrank (ZMod (pOf g)) (annKer (bAlg (endD g ρ C) (opF C g X) (trD g S)) φ)) →
      jX C g.1 X S < (qX C g.1 X S).1.length) ∧
    (¬ jX C g.1 X S < (qX C g.1 X S).1.length → gX C g.1 X S = []) := by
  have hB := bX_E hT hC hρ hs X S
  have hvalid := bX_valid hT hC hρ hs X S
  have hQ : (bI C g.1 X S).QuotSpec (qX C g.1 X S) :=
    (Classical.choose_spec GroupIso.Cited.ron90_quotient).2 _ hvalid
  have hneed := needL_eq hT hC hρ
  obtain ⟨hlen, -, hval, hlen2, hwf, -⟩ := id hQ
  refine ⟨fun hj => ?_, fun hex => ?_, fun hj => ?_⟩
  · obtain ⟨ha, hann⟩ := (selJ_spec _ _ _ _ _).1 hj
    set jj : Fin (qX C g.1 X S).t := ⟨jX C g.1 X S, hj⟩
    have ha' : (qX C g.1 X S).a jj = 1 := ha
    have hF : (FP (pOf g) (gX C g.1 X S)).Valid := hval jj
    obtain ⟨f, hf, hsurj, hannf⟩ := exists_facH hB hQ jj ha
    have : Fact (Irreducible (FP (pOf g) (gX C g.1 X S)).toPoly) := ⟨hF.irreducible⟩
    have : Fact (FP (pOf g) (gX C g.1 X S)).p.Prime := hp
    have := finite_K _ hF
    let f' : bAlg (endD g ρ C) (opF C g X) (trD g S) →+* (FP (pOf g) (gX C g.1 X S)).K := f
    have hc : fDeg g ρ C * (aDim g ρ C - rDef g ρ C) ≤
        finrank (ZMod (pOf g)) (annKer (bAlg (endD g ρ C) (opF C g X) (trD g S)) f') := by
      have e : annKer _ f' = annC (bI C g.1 X S) (qX C g.1 X S) jj ha := hannf
      rw [e, finrank_annC hQ jj ha, ← hneed]
      exact hann
    have hc0 : 0 < fDeg g ρ C * (aDim g ρ C - rDef g ρ C) := by
      have := W17FMaps.two_c hT hC hρ; omega
    refine ⟨hF, ?_, f', hsurj, hc, fun M x hx => ?_⟩
    · have hne : annKer (bAlg (endD g ρ C) (opF C g X) (trD g S)) f' ≠ ⊥ := by
        intro h
        rw [h, finrank_bot] at hc
        omega
      have h1 := finrank_le_of_annKer f' hsurj hne
      rwa [finrank_K _ hF] at h1
    · -- the value at a listed matrix
      have hxE : (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) ∈ (bI C g.1 X S).E := by
        rw [← hB]; exact x.2
      obtain ⟨c0, hc0'⟩ := (mem_E_iff _).1 hxE
      have hco := coordL_spec (p := pOf g) (g.1.d 1) (bX C g.1 X S) M ⟨c0, hc0'.trans hx⟩
      have hfx := hf _ x (hx.trans hco.symm)
      show _ = f x
      rw [hfx, piE]
      have hlenE : ∀ i < ((List.range (bX C g.1 X S).length).map fun i =>
          entL (qX C g.1 X S) i (jX C g.1 X S)).length,
          ((((List.range (bX C g.1 X S).length).map fun i =>
            entL (qX C g.1 X S) i (jX C g.1 X S))).getD i []).length ≤
              degL (qX C g.1 X S) (jX C g.1 X S) := by
        intro i hi
        rw [List.length_map, List.length_range] at hi
        rw [getD_map_range _ _ _ hi]
        have hw := hwf i (by rw [hlen2]; exact hi) jj
        have hrow : (((qX C g.1 X S).2.2.getD i []).getD (jX C g.1 X S) []).getD 0 [] ∈
            ((qX C g.1 X S).2.2.getD i []).getD (jX C g.1 X S) [] :=
          W15T23.getD_mem' (by rw [hw.1, ha']; omega)
        have hr := hw.2 _ hrow
        have hent : entL (qX C g.1 X S) i (jX C g.1 X S) ∈
            (((qX C g.1 X S).2.2.getD i []).getD (jX C g.1 X S) []).getD 0 [] :=
          W15T23.getD_mem' (by rw [hr.1, ha']; omega)
        exact (hr.2 _ hent).1.le
      rw [dec_combE hF _ _ _ hlenE, List.length_map, List.length_range,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [getD_map_range _ _ _ i.2, nsmul_eq_mul]
      congr 1
      show ((GroupIso.GroupIsoSec.ModAlg.velt (coordL (pOf g) (g.1.d 1) (bX C g.1 X S) M) i : ℕ) :
        (FP (pOf g) (gX C g.1 X S)).K) = ((decFp (pOf g) _ : ZMod (pOf g)).val : _)
      rw [decFp, ZMod.val_natCast]
      exact (FqLA.natCast_mod_p (F := FP (pOf g) (gX C g.1 X S)) _).symm
  · have key := exists_field_quot_iff hB hQ (fDeg g ρ C * (aDim g ρ C - rDef g ρ C))
    obtain ⟨jj, ha, hc⟩ := key.1 hex
    refine (selJ_spec _ _ _ _ _).2 ⟨jj, jj.2, ha, ?_⟩
    rw [hneed, ← finrank_annC hQ jj ha]
    exact hc
  · unfold gX
    rw [List.getD_eq_default]
    rw [hlen]
    exact Nat.le_of_not_lt hj

end GroupIso.W18FMaps
