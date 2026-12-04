import GroupIso.Deg2.W5Cl.OddMTC.Spans

/-!
# Correctness of the odd lifting algorithm

`linear:represented-algebra-outputs`. `oddNormAlg_spec`: on a valid instance over an odd prime field, with a
correct semisimple step (`SSQInst.SpecOver`) and a correct radical (`AlgInst.RadSpec`), the
output of `oddNormAlg` is a solution of `x^* x = h` (or `none` when there is none) and a list of
units generating `U(F)` (`NormInst.Spec`).
-/

namespace GroupIso.W7ClOdd

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC
  GroupIso.FqLA Matrix

theorem exists_units_list {K : Type*} [CommRing K] (dec : FElt → K) (n : ℕ) (L : List FPair)
    (h : ∀ l ∈ L, IsUnit (decPair dec n l)) :
    ∃ gs : List (E n K)ˣ, List.Forall₂ (fun (l : FPair) (u : (E n K)ˣ) => decPair dec n l = u) L gs := by
  induction L with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons l L ih =>
    obtain ⟨gs, hgs⟩ := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    exact ⟨(h l List.mem_cons_self).unit :: gs, List.Forall₂.cons rfl hgs⟩

/-- Over a field presented with degree one, every element is a natural number. -/
theorem exists_natCast_of_deg_one {F : FieldPres} (hF : F.Valid) (hdeg : F.deg = 1) (a : F.K) :
    ∃ m : ℕ, (m : F.K) = a := by
  have hsum := (powBasis hF).sum_repr a
  have hi : ∀ i : Fin F.deg, (i : ℕ) = 0 := fun i => by have := i.2; omega
  simp only [powBasis_apply, hi, pow_zero] at hsum
  have := Fact.mk hF.prime
  refine ⟨(∑ i, (powBasis hF).repr a i).val, ?_⟩
  conv_rhs => rw [← hsum]
  rw [← Finset.sum_smul, Algebra.smul_def, mul_one, ← map_natCast (algebraMap (ZMod F.p) F.K),
    ZMod.natCast_zmod_val]

section Spec

variable {x : NormInst} (hx : ValidOdd x)

local notation "KK" => x.field.K
local notation "EE" => E x.n x.field.K
local notation "st" => estar x.n x.field.K
local notation "TT" => 2 * x.n * x.n

include hx in
/-- **Newton iteration gives exact solutions**: after `2n²` steps from `x₀ ∈ F^×` with
`x₀^* x₀ - h ∈ J^k`, `k ≥ 1`, the result is an exact solution in `F^×` congruent to `x₀` modulo
`J^k`. -/
theorem newton_exact {hinv h x0 : EE} (hh : h ∈ x.FF) (hhs : st h = h) (hinvF : hinv ∈ x.FF)
    (hhi : hinv * h = 1) (hih : h * hinv = 1) (hxF : x0 ∈ x.FF) (hxu : IsUnit x0) {k : ℕ}
    (hk : 1 ≤ k) (he : st x0 * x0 - h ∈ x.JJ ^ k) :
    (newtonE (cK x.field) hinv h)^[TT] x0 ∈ x.FF ∧ IsUnit ((newtonE (cK x.field) hinv h)^[TT] x0) ∧
      (newtonE (cK x.field) hinv h)^[TT] x0 - x0 ∈ x.JJ ^ k ∧
      st ((newtonE (cK x.field) hinv h)^[TT] x0) * (newtonE (cK x.field) hinv h)^[TT] x0 = h := by
  have := Fact.mk hx.1.prime
  have := Fact.mk hx.1.irreducible
  obtain ⟨g1, g2, g3, g4⟩ := newtonE_iter_spec (two_mul_cK hx.1 hx.2.1) hh hhs hinvF hhi hih hxF
    hxu hk he TT
  refine ⟨g1, g2, g3, ?_⟩
  have hle := mem_pow_of_le (B := decTuple x.field.dec x.n x.B x.B.length)
    (by omega : 1 ≤ TT + 1) (by omega : TT + 1 ≤ k + TT) g4
  rw [radF_pow_eq_bot, Submodule.mem_bot, sub_eq_zero] at hle
  exact hle

include hx in
/-- The unitary lifts of the kernel generators: for `b ∈ J^i`, the Newton lift `r` of
`1 + skew b` lies in `U(F)` and `r ≡ 1 + skew b (mod J^{i+1})`. -/
theorem kerLift_spec {i : ℕ} (hi : 1 ≤ i) {b : FPair} (hb : decPair x.field.dec x.n b ∈ x.JJ ^ i) :
    decPair x.field.dec x.n (newtonRun x.field x.n (oneP x.field x.n) (oneP x.field x.n)
        (kerStart x.field x.n b) TT) ∈ x.FF ∧
      IsUnit (decPair x.field.dec x.n (newtonRun x.field x.n (oneP x.field x.n) (oneP x.field x.n)
        (kerStart x.field x.n b) TT)) ∧
      st (decPair x.field.dec x.n (newtonRun x.field x.n (oneP x.field x.n) (oneP x.field x.n)
        (kerStart x.field x.n b) TT)) * decPair x.field.dec x.n (newtonRun x.field x.n
          (oneP x.field x.n) (oneP x.field x.n) (kerStart x.field x.n b) TT) = 1 ∧
      decPair x.field.dec x.n (newtonRun x.field x.n (oneP x.field x.n) (oneP x.field x.n)
        (kerStart x.field x.n b) TT) - 1 - skew (cK x.field) (decPair x.field.dec x.n b) ∈
          x.JJ ^ (i + 1) := by
  have := Fact.mk hx.1.prime
  have := Fact.mk hx.1.irreducible
  have hF := hx.1
  have h2 := hx.2.1
  rw [decPair_newtonRun hF h2, decPair_oneP hF, decPair_kerStart hF h2]
  set s := skew (cK x.field) (decPair x.field.dec x.n b)
  have hs : s ∈ x.JJ ^ i := skew_mem_pow hi hb
  have hsJ : s ∈ x.JJ := radF_pow_le_radF i hi hs
  obtain ⟨u, hu, -⟩ := radF_unit hsJ
  have hxF : 1 + s ∈ x.FF := (FAlg _).add_mem (FAlg _).one_mem (radF_le_FAlg hsJ)
  have hss : st s = -s := star_skew _
  have he : st (1 + s) * (1 + s) - 1 ∈ x.JJ ^ (i + i) := by
    have e : st (1 + s) * (1 + s) - 1 = -(s * s) := by
      rw [(estar x.n x.field.K).map_add, (estar x.n x.field.K).map_one, hss]; noncomm_ring
    rw [e]
    exact Submodule.neg_mem _ (mul_mem_pow hs hs)
  obtain ⟨g1, g2, g3, g4⟩ := newton_exact hx (FAlg _).one_mem (by simp) (FAlg _).one_mem
    (one_mul 1) (one_mul 1) hxF (hu ▸ u.isUnit) (by omega) he
  refine ⟨g1, g2, g4, ?_⟩
  rw [sub_sub]
  exact pow_two_le hi g3

include hx in
/-- **Correctness of the odd lifting algorithm** (`linear:represented-algebra-outputs`). -/
theorem oddNormAlg_spec {ssqA : NormInst → SSQOut} {radA : AlgInst → List FMat}
    (hS : x.toSSQ.SpecOver x.field.dec (ssqA x))
    (hrad : (toAlgInst x.toSSQ).RadSpec (radA (toAlgInst x.toSSQ))) :
    x.Spec (oddNormAlg ssqA radA x) := by
  have := Fact.mk hx.1.prime
  have := Fact.mk hx.1.irreducible
  obtain ⟨hF, h2, hdeg, hv, hbud⟩ := hx
  have hx : ValidOdd x := ⟨hF, h2, hdeg, hv, hbud⟩
  have hc := two_mul_cK hF h2
  have hhF : x.hh ∈ x.FF := hv.h_mem
  have hhu : IsUnit x.hh := hv.h_unit
  have hhs : st x.hh = x.hh := hv.h_sym
  set hinv : EE := ((hhu.unit⁻¹ : EEˣ) : EE) with hhinv
  have hinvF : hinv ∈ x.FF := inv_mem_FAlg (u := hhu.unit) hhF
  have hhi : hinv * x.hh = 1 := hhu.val_inv_mul
  have hih : x.hh * hinv = 1 := hhu.mul_val_inv
  have hdinv : decPair x.field.dec x.n (invPairL x.field x.n x.h) = hinv :=
    decPair_invPairL hF x.n hih
  change (match (ssqA x).1 with
      | none => ¬∃ y : (EE)ˣ, (y : EE) ∈ x.FF ∧ st y * y - x.hh ∈ x.JJ
      | some w => ∃ y : (EE)ˣ, (y : EE) = decPair x.field.dec x.n w ∧ (y : EE) ∈ x.FF ∧
          st y * y - x.hh ∈ x.JJ) ∧
    ∃ gs : List (EE)ˣ, List.Forall₂ (fun (l : FPair) (u : (EE)ˣ) => decPair x.field.dec x.n l = u)
        (ssqA x).2 gs ∧ (∀ u ∈ gs, (u : EE) ∈ x.FF ∧ st u * u - 1 ∈ x.JJ) ∧
      ∀ g : (EE)ˣ, (g : EE) ∈ x.FF → st g * g - 1 ∈ x.JJ →
        ∃ w ∈ Subgroup.closure {u | u ∈ gs}, (g : EE) - w ∈ x.JJ at hS
  obtain ⟨hsol, gsS, hgsS, hmemS, hgenS⟩ := hS
  refine ⟨?_, ?_⟩
  · simp only [oddNormAlg]
    rcases hout : (ssqA x).1 with _ | w
    · rw [hout] at hsol
      rintro ⟨y, hyF, hyh⟩
      refine hsol ⟨y, hyF, ?_⟩
      exact (congrArg (· ∈ x.JJ) (sub_eq_zero.2 hyh)).mpr (zero_mem _)
    · rw [hout] at hsol
      obtain ⟨y, hyw, hyF, hyh⟩ := hsol
      obtain ⟨g1, g2, -, g4⟩ := newton_exact hx hhF hhs hinvF hhi hih hyF
        y.isUnit le_rfl (by rw [pow_one]; exact hyh)
      refine ⟨g2.unit, ?_, g1, g4⟩
      rw [IsUnit.unit_spec, decPair_newtonRun hF h2, hdinv]
      exact congrArg _ hyw
  · -- the generators
    set acc := (layRun radA x).2 with hacc_def
    set gS : FPair → FPair := fun g => newtonRun x.field x.n (oneP x.field x.n) (oneP x.field x.n) g TT
    set gK : FPair → FPair := fun b => newtonRun x.field x.n (oneP x.field x.n)
      (oneP x.field x.n) (kerStart x.field x.n b) TT
    have hout2 : (oddNormAlg ssqA radA x).2 = (ssqA x).2.map gS ++ acc.map gK := rfl
    have hssF : ∀ g ∈ (ssqA x).2, decPair x.field.dec x.n (gS g) ∈ x.FF ∧
        IsUnit (decPair x.field.dec x.n (gS g)) ∧
        st (decPair x.field.dec x.n (gS g)) * decPair x.field.dec x.n (gS g) = 1 ∧
        decPair x.field.dec x.n g - decPair x.field.dec x.n (gS g) ∈ x.JJ := by
      intro g hg
      obtain ⟨u, hu, hdu⟩ := forall₂_exists_left hgsS hg
      obtain ⟨huF, huh⟩ := hmemS u hu
      obtain ⟨g1, g2, g3, g4⟩ := newton_exact hx (FAlg _).one_mem (by simp) (FAlg _).one_mem
        (one_mul 1) (one_mul 1) huF u.isUnit le_rfl (by rw [pow_one]; exact huh)
      have e : decPair x.field.dec x.n (gS g) =
          (newtonE (cK x.field) 1 1)^[TT] (u : EE) := by
        simp only [gS]
        rw [decPair_newtonRun hF h2, decPair_oneP hF]
        exact congrArg _ hdu
      rw [e, hdu]
      refine ⟨g1, g2, g4, ?_⟩
      rw [pow_one] at g3
      have := Submodule.neg_mem _ g3
      rwa [neg_sub] at this
    obtain ⟨-, hacc, hLs⟩ := layRun_inv hF (radL_span hF hv hrad)
    have hkF : ∀ b ∈ acc, decPair x.field.dec x.n (gK b) ∈ x.FF ∧
        IsUnit (decPair x.field.dec x.n (gK b)) ∧
        st (decPair x.field.dec x.n (gK b)) * decPair x.field.dec x.n (gK b) = 1 := fun b hb =>
      let h := kerLift_spec hx le_rfl (by rw [pow_one]; exact hacc b hb)
      ⟨h.1, h.2.1, h.2.2.1⟩
    have hmem2 : ∀ l ∈ (oddNormAlg ssqA radA x).2, decPair x.field.dec x.n l ∈ x.FF ∧
        IsUnit (decPair x.field.dec x.n l) ∧
        st (decPair x.field.dec x.n l) * decPair x.field.dec x.n l = 1 := by
      intro l hl
      rw [hout2, List.mem_append, List.mem_map, List.mem_map] at hl
      rcases hl with ⟨g, hg, rfl⟩ | ⟨b, hb, rfl⟩
      · exact ⟨(hssF g hg).1, (hssF g hg).2.1, (hssF g hg).2.2.1⟩
      · exact hkF b hb
    obtain ⟨gs, hgs⟩ := exists_units_list x.field.dec x.n _ fun l hl => (hmem2 l hl).2.1
    set Gp := Subgroup.closure {v | v ∈ gs}
    have hGU : Gp ≤ unitaryF (decTuple x.field.dec x.n x.B x.B.length) := by
      refine (Subgroup.closure_le _).2 fun v hv => ?_
      obtain ⟨l, hl, hlv⟩ := forall₂_exists_right hgs hv
      obtain ⟨h1, -, h3⟩ := hmem2 l hl
      rw [hlv] at h1 h3
      exact ⟨h1, h3⟩
    have hinGp : ∀ l ∈ (oddNormAlg ssqA radA x).2, ∃ v ∈ Gp, (v : EE) = decPair x.field.dec x.n l :=
      fun l hl => by
        obtain ⟨v, hv, hlv⟩ := forall₂_exists_left hgs hl
        exact ⟨v, Subgroup.subset_closure hv, hlv.symm⟩
    refine ⟨gs, hgs, fun u => ⟨fun hu => hGU hu, fun ⟨huF, huh⟩ => ?_⟩⟩
    obtain ⟨w, hw, huw⟩ := hgenS u huF (by rw [huh, sub_self]; exact zero_mem _)
    have hlift : ∀ g ∈ {v | v ∈ gsS}, ∃ g' ∈ Gp, (g : EE) - g' ∈ x.JJ := by
      intro g hg
      obtain ⟨l, hl, hlg⟩ := forall₂_exists_right hgsS hg
      have hmem : gS l ∈ (oddNormAlg ssqA radA x).2 := by
        rw [hout2]; exact List.mem_append_left _ (List.mem_map_of_mem hl)
      obtain ⟨v, hvG, hv⟩ := hinGp (gS l) hmem
      refine ⟨v, hvG, ?_⟩
      rw [hv, ← hlg]
      exact (hssF l hl).2.2.2
    obtain ⟨w', hw'G, hww'⟩ := near_of_mem_closure Gp (fun g hg => (hmemS g hg).1) hlift hGU hw
    have hw'U := hGU hw'G
    have hvU : u * w'⁻¹ ∈ unitaryF (decTuple x.field.dec x.n x.B x.B.length) :=
      (unitaryF _).mul_mem ⟨huF, huh⟩ ((unitaryF _).inv_mem hw'U)
    have hv1 : ((u * w'⁻¹ : (EE)ˣ) : EE) - 1 ∈ x.JJ ^ 1 := by
      have e : ((u * w'⁻¹ : (EE)ˣ) : EE) - 1 =
          (((u : EE) - w) + ((w : EE) - w')) * ((w'⁻¹ : (EE)ˣ) : EE) := by
        rw [Units.val_mul, sub_add_sub_cancel, sub_mul, Units.mul_inv]
      rw [e, pow_one]
      exact radF_mul_right ((unitaryF _).inv_mem hw'U).1 (Submodule.add_mem _ huw hww')
    have hlayH : ∀ i, 1 ≤ i → i ≤ TT → ∃ (r : ℕ) (b : Fin r → EE) (γ : Fin r → (EE)ˣ),
        Submodule.span KK (Set.range b) = x.JJ ^ i ∧ (∀ k, γ k ∈ Gp) ∧
          ∀ k, (γ k : EE) - 1 - skew (cK x.field) (b k) ∈ x.JJ ^ (i + 1) := by
      intro i hi hiT
      obtain ⟨L, hLacc, hLspan⟩ := hLs i hi hiT
      have hγ : ∀ k : Fin L.length, ∃ v ∈ Gp, (v : EE) = decPair x.field.dec x.n (gK L[k]) :=
        fun k => by
          have hmem : gK L[k] ∈ (oddNormAlg ssqA radA x).2 := by
            rw [hout2]; exact List.mem_append_right _ (List.mem_map_of_mem (hLacc _ (List.getElem_mem _)))
          exact hinGp _ hmem
      choose γ hγG hγe using hγ
      refine ⟨L.length, fun k => decPair x.field.dec x.n L[k], γ, ?_, hγG, fun k => ?_⟩
      · rw [range_getElem_eq (decPair x.field.dec x.n) L]
        exact hLspan
      · rw [hγe k]
        have hb : decPair x.field.dec x.n L[k] ∈ x.JJ ^ i := by
          rw [← hLspan]; exact mem_spanP (List.getElem_mem _)
        exact (kerLift_spec hx hi hb).2.2.2
    have hvG := unitary_mem_of_layers hc Gp (radF_pow_eq_bot (n := x.n))
      (exists_natCast_of_deg_one hF hdeg) hGU hlayH le_rfl hvU hv1
    have : u = u * w'⁻¹ * w' := by group
    rw [this]
    exact Gp.mul_mem hvG hw'G

end Spec

end GroupIso.W7ClOdd
