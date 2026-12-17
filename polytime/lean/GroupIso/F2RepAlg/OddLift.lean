import GroupIso.F2RepAlg.OddMath
import GroupIso.F2RepAlg.SSQ
import GroupIso.Deg2.W5Cl.OddMTC.NormSpec

/-!
# Correctness of the odd lifting algorithm for an arbitrary `*`-stable subalgebra

`linear:represented-algebra-outputs`, for the represented algebras of `linear:represented-algebra-outputs`. The algorithm
`W7ClOdd.oddNormAlg` (Newton steps, bases of the powers `J^i` from `GroupIso.Cited.ron90_radical`,
unitary lifts of `1 + skew(b)`) never reads the tuple `B`; this file restates its correctness
(`Deg2/W5Cl/OddMTC/Spans.lean`, `NormSpec.lean`) for an instance whose basis spans an arbitrary
unital subalgebra `F ≤ M(n, p) × M(n, p)` stable under the exchange-transpose involution.

* `GValidOdd x F`: validity over an odd prime field relative to `F`, with `p^n ≤ budget`.
* `GSpecN x F`: a solution `x₀ ∈ F^×` of `x^* x = h` (or `none` when there is none) and
  generators of `U(F) = {u ∈ F^× : u^* u = 1}`.
* `oddNormAlg_specG`: correctness of `W7ClOdd.oddNormAlg` relative to `F`.
-/

namespace GroupIso.F2RepAlg

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC
  GroupIso.FqLA GroupIso.W7ClOdd Matrix

/-- **Validity over an odd prime field relative to `F`**: a valid presentation of `F_p`, `p`
odd, of degree one; the data of `GValid` (a basis of the `*`-stable subalgebra `F`, and
`h ∈ F^×` with `h^* = h`); and `p^n ≤ budget`. -/
def GValidOdd (x : NormInst) (F : Subalgebra x.field.K (E x.n x.field.K)) : Prop :=
  x.field.Valid ∧ x.field.p ≠ 2 ∧ x.field.deg = 1 ∧ GValid x.toSSQ F ∧ x.field.p ^ x.n ≤ x.budget

/-- **The norm equation in `F`, with all its solutions** (`linear:framework-reduction`, `linear:represented-algebra-outputs`):
(1) a solution `x₀ ∈ F^×` of `x^* x = h`, or `none` when there is none; (2) units of `E`
generating `U(F) = {u ∈ F^× : u^* u = 1}`. -/
def GSpecN (x : NormInst) (F : Subalgebra x.field.K (E x.n x.field.K))
    (out : Option FPair × List FPair) : Prop :=
  (match out.1 with
    | none => ¬∃ y : (E x.n x.field.K)ˣ, (y : E x.n x.field.K) ∈ F ∧
        estar x.n x.field.K y * y = x.toSSQ.hE x.field.dec
    | some w => ∃ y : (E x.n x.field.K)ˣ, (y : E x.n x.field.K) = decPair x.field.dec x.n w ∧
        (y : E x.n x.field.K) ∈ F ∧ estar x.n x.field.K y * y = x.toSSQ.hE x.field.dec) ∧
  ∃ gs : List (E x.n x.field.K)ˣ,
    List.Forall₂ (fun (l : FPair) (u : (E x.n x.field.K)ˣ) => decPair x.field.dec x.n l = u)
      out.2 gs ∧
    ∀ u : (E x.n x.field.K)ˣ, u ∈ Subgroup.closure {v | v ∈ gs} ↔
      ((u : E x.n x.field.K) ∈ F ∧ estar x.n x.field.K u * u = 1)

/-! ### The radical -/

section Rad

variable {x : NormInst} (hFx : x.field.Valid) {F : Subalgebra x.field.K (E x.n x.field.K)}
  (hv : GValid x.toSSQ F)

include hFx hv in
/-- **`radL` spans `J`.** -/
theorem radL_spanG {radA : AlgInst → List FMat}
    (hrad : (toAlgInst x.toSSQ).RadSpec (radA (toAlgInst x.toSSQ))) :
    spanP x.field.dec x.n (radL radA x) = radS F := by
  have := Fact.mk hFx.prime
  have := Fact.mk hFx.irreducible
  set out := radA (toAlgInst x.toSSQ)
  obtain ⟨-, hspan⟩ := hrad
  have hmemR : ∀ A ∈ out, (toAlgInst x.toSSQ).dec A ∈ (toAlgInst x.toSSQ).radSet := fun A hA => by
    rw [← hspan]; exact Submodule.subset_span ⟨A, hA, rfl⟩
  have hrec := fun A (hA : A ∈ out) => recoverL_specG (y := x.toSSQ) hFx hv (hmemR A hA).1
  apply le_antisymm
  · rw [spanP, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hw
    obtain ⟨h1, h2⟩ := hrec A hA
    have := (iotaE_mem_radSet_iffG hFx hv h1).1 (h2 ▸ hmemR A hA)
    exact this
  · intro z hz
    have hzF : z ∈ F := radS_le hz
    have hzR := (iotaE_mem_radSet_iffG hFx hv hzF).2 hz
    rw [← hspan] at hzR
    set S : Set (E x.n x.field.K) := {z | ∃ w ∈ radL radA x, decPair x.field.dec x.n w = z}
    have hset : {M | ∃ A ∈ out, (toAlgInst x.toSSQ).dec A = M} = (iotaLin hFx) '' S := by
      ext M
      simp only [Set.mem_ofPred_eq, S, radL, List.mem_map, iotaLin_apply]
      constructor
      · rintro ⟨A, hA, rfl⟩
        exact ⟨_, ⟨_, ⟨A, hA, rfl⟩, rfl⟩, (hrec A hA).2⟩
      · rintro ⟨_, ⟨_, ⟨A, hA, rfl⟩, rfl⟩, rfl⟩
        exact ⟨A, hA, (hrec A hA).2.symm⟩
    have hzR' : iotaLin hFx z ∈ Submodule.span (ZMod x.field.p) (iotaLin hFx '' S) := by
      rw [← hset]; exact hzR
    rw [← Submodule.map_span] at hzR'
    obtain ⟨z', hz', hzz'⟩ := hzR'
    have : z' = z := iotaE_injective hFx hzz'
    rw [← this]
    exact Submodule.span_le_restrictScalars (ZMod x.field.p) x.field.K S hz'

end Rad

/-! ### The layers -/

/-- The invariant of the layer loop after `k` steps. -/
def LayInvG (x : NormInst) (F : Subalgebra x.field.K (E x.n x.field.K)) (k : ℕ) (st : List FPair × List FPair) : Prop :=
  spanP x.field.dec x.n st.1 = radS F ^ (k + 1) ∧ (∀ b ∈ st.2, decPair x.field.dec x.n b ∈ radS F) ∧
    ∀ j, 1 ≤ j → j ≤ k → ∃ L : List FPair, (∀ b ∈ L, b ∈ st.2) ∧ spanP x.field.dec x.n L = radS F ^ j

theorem layStep_invG {x : NormInst} {F : Subalgebra x.field.K (E x.n x.field.K)} (hF : x.field.Valid) {R : List FPair}
    (hR : spanP x.field.dec x.n R = radS F) {k : ℕ} {st : List FPair × List FPair}
    (h : LayInvG x F k st) : LayInvG x F (k + 1) (layStep (x, R) st) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun b hb => ?_, fun j hj hjk => ?_⟩
  · simp only [layStep]
    rw [basisP_span hF, prodsP_span hF, h1, hR, ← pow_succ]
  · simp only [layStep, List.mem_append] at hb
    rcases hb with hb | hb
    · exact h2 b hb
    · have := mem_spanP (dec := x.field.dec) (n := x.n) hb
      rw [h1] at this
      exact radS_pow_le_radS (k + 1) (by omega) this
  · rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · obtain ⟨L, hL, hspan⟩ := h3 j hj (by omega)
      exact ⟨L, fun b hb => List.mem_append_left _ (hL b hb), hspan⟩
    · obtain rfl : j = k + 1 := by omega
      exact ⟨st.1, fun b hb => List.mem_append_right _ hb, h1⟩

/-- **The layer loop** produces bases of all `J^i`, `1 ≤ i ≤ 2n²`. -/
theorem layRun_invG {x : NormInst} {F : Subalgebra x.field.K (E x.n x.field.K)} (hF : x.field.Valid) {radA : AlgInst → List FMat}
    (hR : spanP x.field.dec x.n (radL radA x) = radS F) :
    LayInvG x F (2 * x.n * x.n) (layRun radA x) := by
  rw [layRun, loopFuel_eq_iterate]
  have e : (fun s : List FPair × List FPair => if (fun _ => false) s = true then s else
      layStep (x, radL radA x) s) = layStep (x, radL radA x) := by funext s; simp
  rw [e]
  have base : LayInvG x F 0 (basisP x.field x.n (radL radA x), []) :=
    ⟨by rw [basisP_span hF, hR, zero_add, pow_one], by simp, fun j hj hj0 => by omega⟩
  suffices ∀ k, LayInvG x F k ((layStep (x, radL radA x))^[k]
      (basisP x.field x.n (radL radA x), [])) from this _
  intro k
  induction k with
  | zero => exact base
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact layStep_invG hF hR ih

section Spec

variable {x : NormInst} {F : Subalgebra x.field.K (E x.n x.field.K)} (hx : GValidOdd x F)

local notation "KK" => x.field.K
local notation "EE" => E x.n x.field.K
local notation "st" => estar x.n x.field.K
local notation "TT" => 2 * x.n * x.n

include hx in
/-- **Newton iteration gives exact solutions**: after `2n²` steps from `x₀ ∈ F^×` with
`x₀^* x₀ - h ∈ J^k`, `k ≥ 1`, the result is an exact solution in `F^×` congruent to `x₀` modulo
`J^k`. -/
theorem newton_exactG {hinv h x0 : EE} (hh : h ∈ F) (hhs : st h = h) (hinvF : hinv ∈ F)
    (hhi : hinv * h = 1) (hih : h * hinv = 1) (hxF : x0 ∈ F) (hxu : IsUnit x0) {k : ℕ}
    (hk : 1 ≤ k) (he : st x0 * x0 - h ∈ radS F ^ k) :
    (newtonE (cK x.field) hinv h)^[TT] x0 ∈ F ∧ IsUnit ((newtonE (cK x.field) hinv h)^[TT] x0) ∧
      (newtonE (cK x.field) hinv h)^[TT] x0 - x0 ∈ radS F ^ k ∧
      st ((newtonE (cK x.field) hinv h)^[TT] x0) * (newtonE (cK x.field) hinv h)^[TT] x0 = h := by
  have := Fact.mk hx.1.prime
  have := Fact.mk hx.1.irreducible
  obtain ⟨g1, g2, g3, g4⟩ := newtonE_iter_specG hx.2.2.2.1.star (two_mul_cK hx.1 hx.2.1) hh hhs hinvF hhi hih hxF
    hxu hk he TT
  refine ⟨g1, g2, g3, ?_⟩
  have hle := mem_pow_of_leG (F := F)
    (by omega : 1 ≤ TT + 1) (by omega : TT + 1 ≤ k + TT) g4
  rw [radS_pow_eq_bot, Submodule.mem_bot, sub_eq_zero] at hle
  exact hle

include hx in
/-- The unitary lifts of the kernel generators: for `b ∈ J^i`, the Newton lift `r` of
`1 + skew b` lies in `U(F)` and `r ≡ 1 + skew b (mod J^{i+1})`. -/
theorem kerLift_specG {i : ℕ} (hi : 1 ≤ i) {b : FPair} (hb : decPair x.field.dec x.n b ∈ radS F ^ i) :
    decPair x.field.dec x.n (newtonRun x.field x.n (oneP x.field x.n) (oneP x.field x.n)
        (kerStart x.field x.n b) TT) ∈ F ∧
      IsUnit (decPair x.field.dec x.n (newtonRun x.field x.n (oneP x.field x.n) (oneP x.field x.n)
        (kerStart x.field x.n b) TT)) ∧
      st (decPair x.field.dec x.n (newtonRun x.field x.n (oneP x.field x.n) (oneP x.field x.n)
        (kerStart x.field x.n b) TT)) * decPair x.field.dec x.n (newtonRun x.field x.n
          (oneP x.field x.n) (oneP x.field x.n) (kerStart x.field x.n b) TT) = 1 ∧
      decPair x.field.dec x.n (newtonRun x.field x.n (oneP x.field x.n) (oneP x.field x.n)
        (kerStart x.field x.n b) TT) - 1 - skew (cK x.field) (decPair x.field.dec x.n b) ∈
          radS F ^ (i + 1) := by
  have := Fact.mk hx.1.prime
  have := Fact.mk hx.1.irreducible
  have hF := hx.1
  have h2 := hx.2.1
  rw [decPair_newtonRun hF h2, decPair_oneP hF, decPair_kerStart hF h2]
  set s := skew (cK x.field) (decPair x.field.dec x.n b)
  have hs : s ∈ radS F ^ i := skew_mem_powG hx.2.2.2.1.star hi hb
  have hsJ : s ∈ radS F := radS_pow_le_radS i hi hs
  obtain ⟨u, hu, -⟩ := radS_unit hsJ
  have hxF : 1 + s ∈ F := F.add_mem F.one_mem (radS_le hsJ)
  have hss : st s = -s := star_skewG _
  have he : st (1 + s) * (1 + s) - 1 ∈ radS F ^ (i + i) := by
    have e : st (1 + s) * (1 + s) - 1 = -(s * s) := by
      rw [(estar x.n x.field.K).map_add, (estar x.n x.field.K).map_one, hss]; noncomm_ring
    rw [e]
    exact Submodule.neg_mem _ (mul_mem_powG hs hs)
  obtain ⟨g1, g2, g3, g4⟩ := newton_exactG hx F.one_mem (by simp) F.one_mem
    (one_mul 1) (one_mul 1) hxF (hu ▸ u.isUnit) (by omega) he
  refine ⟨g1, g2, g4, ?_⟩
  rw [sub_sub]
  exact pow_two_leG hi g3

include hx in
/-- **Correctness of the odd lifting algorithm** (`linear:represented-algebra-outputs`). -/
theorem oddNormAlg_specG {ssqA : NormInst → SSQOut} {radA : AlgInst → List FMat}
    (hSS : GSpec x.toSSQ F (ssqA x))
    (hrad : (toAlgInst x.toSSQ).RadSpec (radA (toAlgInst x.toSSQ))) :
    GSpecN x F (oddNormAlg ssqA radA x) := by
  have := Fact.mk hx.1.prime
  have := Fact.mk hx.1.irreducible
  obtain ⟨hF, h2, hdeg, hv, hbud⟩ := hx
  have hx : GValidOdd x F := ⟨hF, h2, hdeg, hv, hbud⟩
  have hS : StarStable F := hv.star
  have hc := two_mul_cK hF h2
  have hhF : x.hh ∈ F := hv.h_mem
  have hhu : IsUnit x.hh := hv.h_unit
  have hhs : st x.hh = x.hh := hv.h_sym
  set hinv : EE := ((hhu.unit⁻¹ : EEˣ) : EE) with hhinv
  have hinvF : hinv ∈ F := inv_mem_S (u := hhu.unit) hhF
  have hhi : hinv * x.hh = 1 := hhu.val_inv_mul
  have hih : x.hh * hinv = 1 := hhu.mul_val_inv
  have hdinv : decPair x.field.dec x.n (invPairL x.field x.n x.h) = hinv :=
    decPair_invPairL hF x.n hih
  change (match (ssqA x).1 with
      | none => ¬∃ y : (EE)ˣ, (y : EE) ∈ F ∧ st y * y - x.hh ∈ radS F
      | some w => ∃ y : (EE)ˣ, (y : EE) = decPair x.field.dec x.n w ∧ (y : EE) ∈ F ∧
          st y * y - x.hh ∈ radS F) ∧
    ∃ gs : List (EE)ˣ, List.Forall₂ (fun (l : FPair) (u : (EE)ˣ) => decPair x.field.dec x.n l = u)
        (ssqA x).2 gs ∧ (∀ u ∈ gs, (u : EE) ∈ F ∧ st u * u - 1 ∈ radS F) ∧
      ∀ g : (EE)ˣ, (g : EE) ∈ F → st g * g - 1 ∈ radS F →
        ∃ w ∈ Subgroup.closure {u | u ∈ gs}, (g : EE) - w ∈ radS F at hSS
  obtain ⟨hsol, gsS, hgsS, hmemS, hgenS⟩ := hSS
  refine ⟨?_, ?_⟩
  · simp only [oddNormAlg]
    rcases hout : (ssqA x).1 with _ | w
    · rw [hout] at hsol
      rintro ⟨y, hyF, hyh⟩
      refine hsol ⟨y, hyF, ?_⟩
      exact (congrArg (· ∈ radS F) (sub_eq_zero.2 hyh)).mpr (zero_mem _)
    · rw [hout] at hsol
      obtain ⟨y, hyw, hyF, hyh⟩ := hsol
      obtain ⟨g1, g2, -, g4⟩ := newton_exactG hx hhF hhs hinvF hhi hih hyF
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
    have hssF : ∀ g ∈ (ssqA x).2, decPair x.field.dec x.n (gS g) ∈ F ∧
        IsUnit (decPair x.field.dec x.n (gS g)) ∧
        st (decPair x.field.dec x.n (gS g)) * decPair x.field.dec x.n (gS g) = 1 ∧
        decPair x.field.dec x.n g - decPair x.field.dec x.n (gS g) ∈ radS F := by
      intro g hg
      obtain ⟨u, hu, hdu⟩ := forall₂_exists_left hgsS hg
      obtain ⟨huF, huh⟩ := hmemS u hu
      obtain ⟨g1, g2, g3, g4⟩ := newton_exactG hx F.one_mem (by simp) F.one_mem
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
    obtain ⟨-, hacc, hLs⟩ := layRun_invG hF (radL_spanG hF hv hrad)
    have hkF : ∀ b ∈ acc, decPair x.field.dec x.n (gK b) ∈ F ∧
        IsUnit (decPair x.field.dec x.n (gK b)) ∧
        st (decPair x.field.dec x.n (gK b)) * decPair x.field.dec x.n (gK b) = 1 := fun b hb =>
      let h := kerLift_specG hx le_rfl (by rw [pow_one]; exact hacc b hb)
      ⟨h.1, h.2.1, h.2.2.1⟩
    have hmem2 : ∀ l ∈ (oddNormAlg ssqA radA x).2, decPair x.field.dec x.n l ∈ F ∧
        IsUnit (decPair x.field.dec x.n l) ∧
        st (decPair x.field.dec x.n l) * decPair x.field.dec x.n l = 1 := by
      intro l hl
      rw [hout2, List.mem_append, List.mem_map, List.mem_map] at hl
      rcases hl with ⟨g, hg, rfl⟩ | ⟨b, hb, rfl⟩
      · exact ⟨(hssF g hg).1, (hssF g hg).2.1, (hssF g hg).2.2.1⟩
      · exact hkF b hb
    obtain ⟨gs, hgs⟩ := exists_units_list x.field.dec x.n _ fun l hl => (hmem2 l hl).2.1
    set Gp := Subgroup.closure {v | v ∈ gs}
    have hGU : Gp ≤ unitaryS hS := by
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
    have hlift : ∀ g ∈ {v | v ∈ gsS}, ∃ g' ∈ Gp, (g : EE) - g' ∈ radS F := by
      intro g hg
      obtain ⟨l, hl, hlg⟩ := forall₂_exists_right hgsS hg
      have hmem : gS l ∈ (oddNormAlg ssqA radA x).2 := by
        rw [hout2]; exact List.mem_append_left _ (List.mem_map_of_mem hl)
      obtain ⟨v, hvG, hv⟩ := hinGp (gS l) hmem
      refine ⟨v, hvG, ?_⟩
      rw [hv, ← hlg]
      exact (hssF l hl).2.2.2
    obtain ⟨w', hw'G, hww'⟩ := near_of_mem_closureG hS Gp (fun g hg => (hmemS g hg).1) hlift hGU hw
    have hw'U := hGU hw'G
    have hvU : u * w'⁻¹ ∈ unitaryS hS :=
      (unitaryS hS).mul_mem ⟨huF, huh⟩ ((unitaryS hS).inv_mem hw'U)
    have hv1 : ((u * w'⁻¹ : (EE)ˣ) : EE) - 1 ∈ radS F ^ 1 := by
      have e : ((u * w'⁻¹ : (EE)ˣ) : EE) - 1 =
          (((u : EE) - w) + ((w : EE) - w')) * ((w'⁻¹ : (EE)ˣ) : EE) := by
        rw [Units.val_mul, sub_add_sub_cancel, sub_mul, Units.mul_inv]
      rw [e, pow_one]
      exact radS_mul_right ((unitaryS hS).inv_mem hw'U).1 (Submodule.add_mem _ huw hww')
    have hlayH : ∀ i, 1 ≤ i → i ≤ TT → ∃ (r : ℕ) (b : Fin r → EE) (γ : Fin r → (EE)ˣ),
        Submodule.span KK (Set.range b) = radS F ^ i ∧ (∀ k, γ k ∈ Gp) ∧
          ∀ k, (γ k : EE) - 1 - skew (cK x.field) (b k) ∈ radS F ^ (i + 1) := by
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
        have hb : decPair x.field.dec x.n L[k] ∈ radS F ^ i := by
          rw [← hLspan]; exact mem_spanP (List.getElem_mem _)
        exact (kerLift_specG hx hi hb).2.2.2
    have hvG := unitary_mem_of_layersG hS hc Gp (radS_pow_eq_bot (n := x.n))
      (exists_natCast_of_deg_one hF hdeg) hGU hlayH le_rfl hvU hv1
    have : u = u * w'⁻¹ * w' := by group
    rw [this]
    exact Gp.mul_mem hvG hw'G

end Spec

end GroupIso.F2RepAlg
