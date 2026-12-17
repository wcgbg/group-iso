import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Data

/-!
# The embedding tests of the greedy choice

For a listed algebra `𝓑_S` whose selected factor `K_S = F_p[x]/(g_S)` exists and a recorded root
`r` of `g_S` in `𝕂`, the candidate generator images `r^(p^k)`, `k < deg g_S` (`candY`), give the
embeddings `τ_y ∘ f_S : 𝓑_S → 𝕂`; `extOK` tests that the embedding extends `ε : 𝔽 → 𝕂` and `valE`
computes its values (`tensor:compatible-field-quotients`: "A quotient field of degree `e ≤ a` embeds in the
subfield `ker(Frob^e − I)`; ... find a root of its defining polynomial").

* `test_sound`: a passing candidate gives a good ring map (extending `ε`, large annihilator) with
  the computed values;
* `test_complete`: every good ring map arises from a passing candidate (two embeddings of `K_S`
  differ by a Frobenius power, `ThreeTensor.exists_frobenius_pow_comp`).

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
open GroupIso.W15T23 (entL)
open GroupIso.W17FMaps (bAlg fd_le_bAlg)
open GroupIso.MTC.Alg (rd addE mulE)

/-! ### Normal forms -/

section Normal

variable {F : FieldPres}

/-- Reduced forms with the same value are equal. -/
theorem red_eq_of_dec_eq (hF : F.Valid) {a b : FElt} (h : F.dec a = F.dec b) :
    FqLA.red F a = FqLA.red F b := by
  have ha := FqLA.coord_dec hF a
  have hb := FqLA.coord_dec hF b
  rw [h] at ha
  rw [ha] at hb
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  have hk : k < F.deg := by simpa using hk1
  have := congrFun hb ⟨k, hk⟩
  simp only at this
  rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at this
  have h1 := FqLA.lt_of_mem_red hF (List.getElem_mem hk1)
  have h2 := FqLA.lt_of_mem_red hF (List.getElem_mem hk2)
  have : ((FqLA.red F a)[k] : ZMod F.p).val = ((FqLA.red F b)[k] : ZMod F.p).val := by rw [this]
  rwa [ZMod.val_cast_of_lt h1, ZMod.val_cast_of_lt h2] at this

theorem rd_rd (hF : F.Valid) (a : FElt) : rd F (rd F a) = rd F a := by
  rw [GroupIso.MTC.Alg.rd_eq_red hF, GroupIso.MTC.Alg.rd_eq_red hF]
  exact red_eq_of_dec_eq hF (FqLA.dec_red hF a)

/-- Normal forms with the same value are equal. -/
theorem eq_of_dec_eq (hF : F.Valid) {a b : FElt} (ha : rd F a = a) (hb : rd F b = b)
    (h : F.dec a = F.dec b) : a = b := by
  rw [← ha, ← hb, GroupIso.MTC.Alg.rd_eq_red hF, GroupIso.MTC.Alg.rd_eq_red hF]
  exact red_eq_of_dec_eq hF h

theorem rd_evalE (hF : F.Valid) (e y : FElt) : rd F (evalE F e y) = evalE F e y := by
  have key : ∀ (l : List ℕ) (acc : FElt), rd F acc = acc →
      rd F (l.foldl (fun acc c => rd F (addE (mulE F acc y) [c])) acc) =
        l.foldl (fun acc c => rd F (addE (mulE F acc y) [c])) acc := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons e l ih => intro acc _; exact ih _ (rd_rd hF _)
  exact key _ _ (rd_rd hF _)

end Normal

/-! ### Frobenius powers -/

theorem frobK_pow_apply {p : ℕ} [Fact p.Prime] (K' : Type*) [Field K'] [Finite K']
    [Algebra (ZMod p) K'] (a : ℕ) (x : K') :
    (GroupIso.W17FMaps.frobK (p := p) K' ^ a) x = x ^ (p ^ a) := by
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]

/-! ### The tests -/

section Test

variable {R : TRoot} {C : ℕ} {g : CallSt} [hp : Fact (pOf g).Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}

/-- Two ring maps from `𝔽` agreeing on the basis `bF` agree. -/
theorem endD_hom_ext (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {K' : Type*} [Ring K'] [Module (ZMod (pOf g)) K']
    (φ ψ : endD g ρ C →+* K')
    (h : ∀ l < (GroupIso.W17FMaps.bF C g.1).length, ∀ x : endD g ρ C,
      (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) =
        decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) ((GroupIso.W17FMaps.bF C g.1).getD l []) →
      φ x = ψ x) : φ = ψ := by
  refine RingHom.ext fun ⟨x, hx⟩ => ?_
  have hx' : x ∈ Submodule.span (ZMod (pOf g)) (Set.range (GroupIso.W17FMaps.bm C g)) := by
    rw [GroupIso.W17FMaps.span_bm hT hC hρ]; exact hx
  have key : ∀ x (hx' : x ∈ Submodule.span (ZMod (pOf g)) (Set.range (GroupIso.W17FMaps.bm C g)))
      (hx : x ∈ endD g ρ C), φ ⟨x, hx⟩ = ψ ⟨x, hx⟩ := by
    intro x hx'
    induction hx' using Submodule.span_induction with
    | mem x hm =>
      intro hx
      obtain ⟨i, rfl⟩ := hm
      exact h i (by simp [GroupIso.W17FMaps.bF]) _ (GroupIso.W17FMaps.getD_bF i).symm
    | zero => intro hx; exact (map_zero φ).trans (map_zero ψ).symm
    | add x z hx1 hz1 ihx ihz =>
      intro hx
      have mx : x ∈ endD g ρ C := by
        have : x ∈ Subalgebra.toSubmodule (endD g ρ C) := by
          rw [← GroupIso.W17FMaps.span_bm hT hC hρ]; exact hx1
        exact this
      have mz : z ∈ endD g ρ C := by
        have : z ∈ Subalgebra.toSubmodule (endD g ρ C) := by
          rw [← GroupIso.W17FMaps.span_bm hT hC hρ]; exact hz1
        exact this
      have e : (⟨x + z, hx⟩ : endD g ρ C) = ⟨x, mx⟩ + ⟨z, mz⟩ := rfl
      rw [e, map_add, map_add, ihx mx, ihz mz]
    | smul c x hx1 ihx =>
      intro hx
      have mx : x ∈ endD g ρ C := by
        have : x ∈ Subalgebra.toSubmodule (endD g ρ C) := by
          rw [← GroupIso.W17FMaps.span_bm hT hC hρ]; exact hx1
        exact this
      have e : (⟨c • x, hx⟩ : endD g ρ C) = c • ⟨x, mx⟩ := rfl
      rw [e, ringHom_zsmul', ringHom_zsmul', ihx mx]
  exact key x hx' hx

/-- **Soundness and completeness of the embedding tests** for a listed algebra `𝓑_S` with a
selected factor and a recorded root `r` of its polynomial in `𝕂`. -/
theorem test_spec (hT : TIn R C g) (hC : GroupIso.W9Deep.lcC1 ≤ C)
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) (hs : sameType C g.1 ≠ none) (X : FVec) (S : FVec × FVec)
    (t : ℕ) (hKv : (FP (pOf g) (kData C g.1).1).Valid)
    [Fact (Irreducible (FP (pOf g) (kData C g.1).1).toPoly)] [Finite (FP (pOf g) (kData C g.1).1).K]
    (hj : jX C g.1 X S < (qX C g.1 X S).1.length)
    (hrt : evalR (gX C g.1 X S) ((FP (pOf g) (kData C g.1).1).dec (rootL C g.1 t)) = 0)
    (ε : endD g ρ C →+* (FP (pOf g) (kData C g.1).1).K)
    (hε : ∀ l < (GroupIso.W17FMaps.bF C g.1).length, ∀ x : endD g ρ C,
      (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) =
        decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) ((GroupIso.W17FMaps.bF C g.1).getD l []) →
      ε x = (FP (pOf g) (kData C g.1).1).dec (epsE C g.1 l)) :
    (∀ y ∈ candY C g.1 X S t, extOK C g.1 X S y = true →
      ∃ ψ : bAlg (endD g ρ C) (opF C g X) (trD g S) →+* (FP (pOf g) (kData C g.1).1).K,
        Good (K := (FP (pOf g) (kData C g.1).1).K) (endD g ρ C) (opF C g X) (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) ε
          (trD g S) ψ ∧
        ∀ (M : FMat) (x : bAlg (endD g ρ C) (opF C g X) (trD g S)),
          (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) =
            decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) M →
          (FP (pOf g) (kData C g.1).1).dec (valE C g.1 X S y M) = ψ x) ∧
    (∀ ψ : bAlg (endD g ρ C) (opF C g X) (trD g S) →+* (FP (pOf g) (kData C g.1).1).K,
      Good (K := (FP (pOf g) (kData C g.1).1).K) (endD g ρ C) (opF C g X) (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) ε
          (trD g S) ψ →
      ∃ y ∈ candY C g.1 X S t, extOK C g.1 X S y = true ∧
        ∀ (M : FMat) (x : bAlg (endD g ρ C) (opF C g X) (trD g S)),
          (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) =
            decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) M →
          (FP (pOf g) (kData C g.1).1).dec (valE C g.1 X S y M) = ψ x) := by
  obtain ⟨hFS, -, f, hsurj, hc, hpiE⟩ := (S_data hT hC hρ hs X S).1 hj
  have : Fact (Irreducible (FP (pOf g) (gX C g.1 X S)).toPoly) := ⟨hFS.irreducible⟩
  have : Fact (FP (pOf g) (gX C g.1 X S)).p.Prime := hp
  have := finite_K _ hFS
  have hc2 : g.1.d 1 < 2 * (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) := W17FMaps.two_c hT hC hρ
  -- the embeddings at the roots
  let ψy : ∀ y : FElt, evalR (gX C g.1 X S) ((FP (pOf g) (kData C g.1).1).dec y) = 0 → (bAlg (endD g ρ C) (opF C g X) (trD g S)) →+* (FP (pOf g) (kData C g.1).1).K := fun y hy =>
    (tauY (F := FP (pOf g) (gX C g.1 X S)) (algebraMap (ZMod (pOf g)) (FP (pOf g) (kData C g.1).1).K) ((FP (pOf g) (kData C g.1).1).dec y) hy).comp f
  have hval : ∀ y hy (M : FMat) (x : (bAlg (endD g ρ C) (opF C g X) (trD g S))),
      (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) =
        decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) M → (FP (pOf g) (kData C g.1).1).dec (valE C g.1 X S y M) = ψy y hy x := by
    intro y hy M x hx
    have e : ψy y hy x = tauY (F := FP (pOf g) (gX C g.1 X S)) (algebraMap (ZMod (pOf g)) (FP (pOf g) (kData C g.1).1).K)
      ((FP (pOf g) (kData C g.1).1).dec y) hy (f x) := rfl
    rw [e, ← hpiE M x hx, tauY_dec, valE, kPres_eq, dec_evalE hKv]
  have hann : ∀ y hy, annKer (bAlg (endD g ρ C) (opF C g X) (trD g S)) (ψy y hy) =
      annKer (bAlg (endD g ρ C) (opF C g X) (trD g S)) f := fun y hy =>
    annKer_comp_inj f (tauY (F := FP (pOf g) (gX C g.1 X S))
      (algebraMap (ZMod (pOf g)) (FP (pOf g) (kData C g.1).1).K) _ hy) (RingHom.injective _)
  -- the candidates are roots
  have hcand : ∀ y ∈ candY C g.1 X S t, evalR (gX C g.1 X S) ((FP (pOf g) (kData C g.1).1).dec y) = 0 := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    rw [kPres_eq, dec_frobIt hKv, ← frobK_pow_apply (p := pOf g) (FP (pOf g) (kData C g.1).1).K]
    have h2 : evalR (gX C g.1 X S) ((GroupIso.W17FMaps.frobK (p := pOf g)
        (FP (pOf g) (kData C g.1).1).K ^ k) ((FP (pOf g) (kData C g.1).1).dec (rootL C g.1 t))) =
        (GroupIso.W17FMaps.frobK (p := pOf g) (FP (pOf g) (kData C g.1).1).K ^ k)
          (evalR (gX C g.1 X S) ((FP (pOf g) (kData C g.1).1).dec (rootL C g.1 t))) :=
      (evalR_map (GroupIso.W17FMaps.frobK (p := pOf g)
        (FP (pOf g) (kData C g.1).1).K ^ k).toRingEquiv.toRingHom _ _).symm
    rw [h2, hrt, map_zero]
  -- the extension test
  have hext : ∀ y hy, extOK C g.1 X S y = true ↔
      ∀ (x : (bAlg (endD g ρ C) (opF C g X) (trD g S))) (hx : (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) ∈ (endD g ρ C)),
        ψy y hy x = ε ⟨x, hx⟩ := by
    intro y hy
    rw [extOK, List.all_eq_true]
    constructor
    · intro h x hx
      have heq : (ψy y hy).comp (Subalgebra.inclusion (fd_le_bAlg (trD g S))).toRingHom = ε := by
        refine endD_hom_ext hT hC hρ _ _ fun l hl z hz => ?_
        have h1 := h l (List.mem_range.2 hl)
        rw [beq_iff_eq] at h1
        have hz' : (z : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) ∈ (bAlg (endD g ρ C) (opF C g X) (trD g S)) :=
          fd_le_bAlg (trD g S) z.2
        rw [hε l hl z hz, ← h1]
        exact (hval y hy _ ⟨z, hz'⟩ hz).symm
      exact congrArg (fun φ => φ ⟨x, hx⟩) heq
    · intro h l hl
      rw [List.mem_range] at hl
      rw [beq_iff_eq]
      have hb := GroupIso.W17FMaps.bm_mem hT hC hρ ⟨l, by simpa [GroupIso.W17FMaps.bF] using hl⟩
      rw [← GroupIso.W17FMaps.getD_bF] at hb
      refine eq_of_dec_eq hKv (rd_evalE hKv _ _) (rd_evalE hKv _ _) ?_
      rw [hval y hy _ ⟨_, fd_le_bAlg (trD g S) hb⟩ rfl, h _ hb, hε l hl ⟨_, hb⟩ rfl]
  refine ⟨fun y hy hok => ⟨ψy y (hcand y hy), ⟨(hext y (hcand y hy)).1 hok, ?_⟩,
    hval y (hcand y hy)⟩, fun ψ ⟨hψF, hψA⟩ => ?_⟩
  · rw [hann]; exact hc
  -- completeness
  have hker : ∀ x, f x = 0 → ψ x = 0 := fun x hx => W17FMaps.ker_eq_of_large f ψ hc2 hc hψA x hx
  let τ : (FP (pOf g) (gX C g.1 X S)).K →+* (FP (pOf g) (kData C g.1).1).K := f.liftOfSurjective hsurj ⟨ψ, fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢; exact hker x hx⟩
  have hτ : ∀ x, τ (f x) = ψ x := fun x => RingHom.liftOfSurjective_comp_apply f hsurj _ x
  let τr := tauY (F := FP (pOf g) (gX C g.1 X S)) (algebraMap (ZMod (pOf g)) (FP (pOf g) (kData C g.1).1).K)
    ((FP (pOf g) (kData C g.1).1).dec (rootL C g.1 t)) hrt
  obtain ⟨a, ha⟩ := GroupIso.W17FMaps.exists_frob_of_ker (p := pOf g) τr τ fun b hb => by
    rw [(map_eq_zero_iff τr τr.injective).1 hb, map_zero]
  set dg := (FP (pOf g) (gX C g.1 X S)).deg
  have hdg : 0 < dg := hFS.deg_pos
  -- the generator of `K_S` is fixed by `p^dg`
  have hroot : (AdjoinRoot.root (FP (pOf g) (gX C g.1 X S)).toPoly) ^ (pOf g ^ dg) =
      AdjoinRoot.root (FP (pOf g) (gX C g.1 X S)).toPoly := by
    have : Fintype (FP (pOf g) (gX C g.1 X S)).K := Fintype.ofFinite _
    have hcard : Fintype.card (FP (pOf g) (gX C g.1 X S)).K = pOf g ^ dg := by
      rw [← FiniteField.pow_finrank_eq_card (pOf g), finrank_K _ hFS]
    rw [← hcard]; exact FiniteField.pow_card _
  set k := a % dg
  have hk : k < dg := Nat.mod_lt _ hdg
  have hτroot : τ (AdjoinRoot.root (FP (pOf g) (gX C g.1 X S)).toPoly) =
      (FP (pOf g) (kData C g.1).1).dec (frobIt (FP (pOf g) (kData C g.1).1) k (rootL C g.1 t)) := by
    rw [ha, frobK_pow_apply, dec_frobIt hKv]
    show τr _ ^ _ = _
    rw [tauY_root]
    have hrr : (FP (pOf g) (kData C g.1).1).dec (rootL C g.1 t) ^ (pOf g ^ dg) = (FP (pOf g) (kData C g.1).1).dec (rootL C g.1 t) := by
      rw [← tauY_root (F := FP (pOf g) (gX C g.1 X S)) (algebraMap (ZMod (pOf g)) (FP (pOf g) (kData C g.1).1).K)
        ((FP (pOf g) (kData C g.1).1).dec (rootL C g.1 t)) hrt, ← map_pow, hroot]
    have hiter : ∀ q : ℕ, (FP (pOf g) (kData C g.1).1).dec (rootL C g.1 t) ^ (pOf g ^ (dg * q)) = (FP (pOf g) (kData C g.1).1).dec (rootL C g.1 t) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hrr]
    conv_lhs => rw [← Nat.div_add_mod a dg, pow_add, pow_mul, hiter]
  have hmem : frobIt (FP (pOf g) (kData C g.1).1) k (rootL C g.1 t) ∈ candY C g.1 X S t :=
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  have hyr := hcand _ hmem
  have hψeq : ψy _ hyr = ψ := by
    refine RingHom.ext fun x => ?_
    have e : ψy _ hyr x = tauY (F := FP (pOf g) (gX C g.1 X S))
        (algebraMap (ZMod (pOf g)) (FP (pOf g) (kData C g.1).1).K) _ hyr (f x) := rfl
    rw [← hτ, e]
    obtain ⟨hy', hτeq⟩ := eq_tauY τ
    have hi : algebraMap (ZMod (pOf g)) (FP (pOf g) (kData C g.1).1).K =
        τ.comp (algebraMap (ZMod (pOf g)) (FP (pOf g) (gX C g.1 X S)).K) := Subsingleton.elim _ _
    rw [tauY_congr (h' := hy') hi hτroot.symm]
    exact (congrArg (fun φ => φ (f x)) hτeq).symm
  refine ⟨_, hmem, (hext _ hyr).2 fun x hx => by rw [hψeq]; exact hψF x hx, fun M x hx => ?_⟩
  rw [hval _ hyr M x hx, hψeq]

end Test

end GroupIso.W18FMaps
