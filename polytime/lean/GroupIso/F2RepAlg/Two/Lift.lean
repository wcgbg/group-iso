import GroupIso.F2RepAlg.Two.Main
import GroupIso.F2RepAlg.OddLift
import GroupIso.MTC.Alg.W6.Lift

/-!
# The norm equation through all radical layers, for an arbitrary `*`-stable subalgebra

`thm:matrix-tuple-now`, `linear:represented-algebra-outputs`, for the represented algebras of `linear:represented-algebra-outputs` in
characteristic `2`. The algorithm `W6MTC.normAlg` (the semisimple step, then one layer step per
radical layer, and a second run with `h = 1` for the generators of `U(F)`) never reads the tuple
`B`; this file restates its correctness (`MTC/Alg/W6/Lift.lean`) for an instance whose basis spans
an arbitrary `*`-stable subalgebra `F` (`GInst.Valid`).

* `GInst.SemInv`: the state at layer `i`.
* `normAlg_specG`: the output is a solution of `x^* x = h` in `F^×` (or `none`) and generators of
  `U(F)` (`GSpecN`).
-/

namespace GroupIso.F2RepAlg

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg ComputableInPolyTime GroupIso.W6MTC

/-- The instance with `h = 1`, with the same algebra `F`. -/
def oneInstG (x : GInst) : GInst := ⟨oneInst x.toNormInst, x.F⟩

variable (layerA : NormInst × ℕ × FPair × List FPair → Option FPair × List FPair)

namespace GInst

variable (x : GInst)

/-- The state at layer `i`: a solution modulo `J^i` with generators of `H_i` modulo `1 + J^i`,
or `none` when there is no solution modulo `J^i`. -/
def SemInv (i : ℕ) (s : Option FPair × List FPair) : Prop :=
  match s.1 with
  | none => ¬∃ y : (E x.n x.field.K)ˣ, (y : E x.n x.field.K) ∈ x.FF ∧
      estar x.n x.field.K y * y - x.hh ∈ x.JJ ^ i
  | some w => x.SolMod i w ∧ x.GensMod i s.2

end GInst

section Spec

variable {x : GInst}

theorem decPair_normPairL (hF : x.field.Valid) (w : FPair) :
    decPair x.field.dec x.n (normPairL x.field x.n w) = decPair x.field.dec x.n w := by
  simp only [normPairL, decPair, decMat_normMat hF]

theorem solMod_normPairLG (hF : x.field.Valid) {i : ℕ} {w : FPair} (h : x.SolMod i w) :
    x.SolMod i (normPairL x.field x.n w) := by
  obtain ⟨y, hy, h1, h2⟩ := h
  exact ⟨y, by rw [decPair_normPairL hF]; exact hy, h1, h2⟩

theorem gensMod_normPairLG (hF : x.field.Valid) {i : ℕ} {S : List FPair} (h : x.GensMod i S) :
    x.GensMod i (S.map (normPairL x.field x.n)) := by
  obtain ⟨gs, hgs, h1, h2⟩ := h
  refine ⟨gs, ?_, h1, h2⟩
  rw [List.forall₂_map_left_iff]
  exact hgs.imp fun l u h => by rw [decPair_normPairL hF]; exact h

variable {layerA}

/-- **One layer preserves the invariant** (`thm:matrix-tuple-now`). -/
theorem advance_semInvG
    (hL : ∀ (x : GInst) (i : ℕ) (w : FPair) (S : List FPair), x.Valid → 1 ≤ i →
      x.SolMod i w → x.GensMod i S → x.LayerSpec i (layerA (x, i, w, S)))
    (hx : x.Valid) {i : ℕ} (hi : 1 ≤ i) {s : Option FPair × List FPair} (hs : x.SemInv i s) :
    x.SemInv (i + 1) (advance layerA x i s) := by
  have hF := hx.1
  rcases s with ⟨_ | w, S⟩
  · intro ⟨y, hyF, hyh⟩
    exact hs ⟨y, hyF, radS_pow_succ_le i hi hyh⟩
  · obtain ⟨hw, hS⟩ := hs
    have hspec := hL x i w S hx hi hw hS
    simp only [advance, Option.elim]
    unfold GInst.LayerSpec at hspec
    unfold GInst.SemInv
    rcases hout : (layerA (x, i, w, S)).1 with _ | w'
    · rw [hout] at hspec
      exact hspec
    · rw [hout] at hspec
      obtain ⟨h1, h2, h3⟩ := hspec
      refine ⟨solMod_normPairLG hF h1, ?_⟩
      rw [List.take_of_length_le h3]
      exact gensMod_normPairLG hF h2

/-- The state after `lem:semisimple-quotient` satisfies the invariant at layer `1`. -/
theorem ssq_semInvG {ssqA : SSQInst → SSQOut}
    (hS : ∀ (y : SSQInst) (F : Subalgebra y.field.K (E y.n y.field.K)), y.field.Valid →
      y.field.p = 2 → GValid y F → GSpec y F (ssqA y)) (hx : x.Valid) :
    x.SemInv 1 (ssqA x.toSSQ) := by
  have hspec := hS x.toSSQ x.F hx.1 hx.2.1 hx.2.2.1
  obtain ⟨hsol, gs, hgs, hmem, hgen⟩ := hspec
  unfold GInst.SemInv
  rcases hout : (ssqA x.toSSQ).1 with _ | w
  · rw [hout] at hsol
    rw [pow_one]
    exact hsol
  · rw [hout] at hsol
    obtain ⟨y, hy, hyF, hyh⟩ := hsol
    refine ⟨⟨y, hy, hyF, by rw [pow_one]; exact hyh⟩, gs, hgs, fun u hu => ?_, fun g hg hgh => ?_⟩
    · rw [pow_one]; exact hmem u hu
    · rw [pow_one] at hgh ⊢; exact hgen g hg hgh

theorem stepL_iterateG (hL : ∀ (x : GInst) (i : ℕ) (w : FPair) (S : List FPair), x.Valid →
      1 ≤ i → x.SolMod i w → x.GensMod i S → x.LayerSpec i (layerA (↑x, i, w, S)))
    (hx : x.Valid) {ssqA : SSQInst → SSQOut}
    (hS : ∀ (y : SSQInst) (F : Subalgebra y.field.K (E y.n y.field.K)), y.field.Valid →
      y.field.p = 2 → GValid y F → GSpec y F (ssqA y)) (k : ℕ) :
    ((W6MTC.stepL layerA x)^[k] (initL layerA ssqA x)).1 = k + 2 ∧
      x.SemInv (k + 2) ((W6MTC.stepL layerA x)^[k] (initL layerA ssqA x)).2 := by
  induction k with
  | zero => exact ⟨rfl, advance_semInvG hL hx le_rfl (ssq_semInvG hS hx)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by simp only [W6MTC.stepL, h1], ?_⟩
    simp only [W6MTC.stepL]
    rw [h1]
    exact advance_semInvG hL hx (by omega) h2

theorem liftRun_semInvG (hL : ∀ (x : GInst) (i : ℕ) (w : FPair) (S : List FPair), x.Valid →
      1 ≤ i → x.SolMod i w → x.GensMod i S → x.LayerSpec i (layerA (↑x, i, w, S)))
    (hx : x.Valid) {ssqA : SSQInst → SSQOut}
    (hS : ∀ (y : SSQInst) (F : Subalgebra y.field.K (E y.n y.field.K)), y.field.Valid →
      y.field.p = 2 → GValid y F → GSpec y F (ssqA y)) :
    x.SemInv (2 * x.n * x.n + 2) (liftRun layerA ssqA x).2 := by
  have h := (stepL_iterateG hL hx hS (2 * x.n * x.n)).2
  have e : liftRun layerA ssqA x = (W6MTC.stepL layerA x)^[2 * x.n * x.n] (initL layerA ssqA x) := by
    rw [liftRun, loopFuel_eq_iterate]
    rfl
  rw [e]
  exact h

/-- The instance with `h = 1` is valid. -/
theorem oneInst_validG (hx : x.Valid) : (oneInstG x).Valid := by
  have hF := hx.1
  obtain ⟨-, h2, hv, hb⟩ := hx
  have h1 : decPair x.field.dec x.n (idMat x.field x.n, idMat x.field x.n) = 1 := by
    simp only [decPair, decMat_idMat hF]; rfl
  refine ⟨hF, h2, ⟨fun M hM => ?_, hv.basis_li, hv.basis_span, hv.star, ?_, ?_, ?_⟩, hb⟩
  · simp only [NormInst.toSSQ, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hM
    rcases hM with hM | hM | hM
    · exact hv.wf M (by simp only [NormInst.toSSQ, List.mem_append]; exact Or.inl hM)
    · rw [hM]; exact wf_idMat hF _
    · rw [hM]; exact wf_idMat hF _
  · change decPair x.field.dec x.n (idMat x.field x.n, idMat x.field x.n) ∈ x.FF
    rw [h1]; exact x.FF.one_mem
  · change IsUnit (decPair x.field.dec x.n (idMat x.field x.n, idMat x.field x.n))
    rw [h1]; exact isUnit_one
  · change estar x.n x.field.K (decPair x.field.dec x.n (idMat x.field x.n, idMat x.field x.n)) =
      decPair x.field.dec x.n (idMat x.field x.n, idMat x.field x.n)
    rw [h1]; simp

/-- `J^{2n² + 2} = 0` (`radS_pow_eq_bot`). -/
theorem JJ_pow_eq_botG (hx : x.Valid) : x.JJ ^ (2 * x.n * x.n + 2) = ⊥ := by
  have := Fact.mk hx.1.irreducible
  have := Fact.mk hx.1.prime
  have h := radS_pow_le_pow (F := x.F) (2 * x.n * x.n + 1) (by omega) 1
  rw [radS_pow_eq_bot] at h
  exact le_bot_iff.1 h

/-- The unitary group `U(F) = {u ∈ F^× : u^* u = 1}`. -/
def unitaryGroupG (x : GInst) (hS : StarStable x.F) : Subgroup (E x.n x.field.K)ˣ where
  carrier := {u | (u : E x.n x.field.K) ∈ x.FF ∧ estar x.n x.field.K u * u = 1}
  mul_mem' {a b} ha hb := by
    refine ⟨x.FF.mul_mem ha.1 hb.1, ?_⟩
    simp only [Units.val_mul, (estar x.n x.field.K).map_mul]
    rw [mul_assoc, ← mul_assoc (estar x.n x.field.K (a : E x.n x.field.K)), ha.2, one_mul, hb.2]
  one_mem' := ⟨x.FF.one_mem, by simp⟩
  inv_mem' {a} ha := by
    have hinv : ((a⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) = estar x.n x.field.K a := by
      calc ((a⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K)
          = estar x.n x.field.K a * a * ((a⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) := by
            rw [ha.2, one_mul]
        _ = estar x.n x.field.K a := by rw [mul_assoc, a.mul_inv, mul_one]
    refine ⟨?_, ?_⟩
    · rw [hinv]; exact hS _ ha.1
    · rw [hinv, (estar x.n x.field.K).invol, ← hinv]; exact a.mul_inv

/-- **Correctness of the lifting** (`thm:matrix-tuple-now`, `linear:represented-algebra-outputs`). -/
theorem normAlg_specG (hL : ∀ (x : GInst) (i : ℕ) (w : FPair) (S : List FPair), x.Valid →
      1 ≤ i → x.SolMod i w → x.GensMod i S → x.LayerSpec i (layerA (↑x, i, w, S)))
    {ssqA : SSQInst → SSQOut} (hS : ∀ (y : SSQInst) (F : Subalgebra y.field.K (E y.n y.field.K)), y.field.Valid →
      y.field.p = 2 → GValid y F → GSpec y F (ssqA y))
    (hx : x.Valid) : GSpecN x.toNormInst x.F (normAlg layerA ssqA x) := by
  have hJ := JJ_pow_eq_botG hx
  have hx1 := oneInst_validG hx
  have h1 := liftRun_semInvG hL hx hS
  have h2 := liftRun_semInvG hL hx1 hS
  refine ⟨?_, ?_⟩
  · unfold GInst.SemInv at h1
    simp only [normAlg]
    rcases hout : (liftRun layerA ssqA x).2.1 with _ | w
    · rw [hout] at h1
      rintro ⟨y, hyF, hyh⟩
      have hyh' : estar x.n x.field.K y * y = x.hh := hyh
      exact h1 ⟨y, hyF, by rw [hyh', sub_self]; exact zero_mem _⟩
    · rw [hout] at h1
      obtain ⟨⟨y, hy, hyF, hyh⟩, -⟩ := h1
      rw [hJ, Submodule.mem_bot, sub_eq_zero] at hyh
      exact ⟨y, hy, hyF, hyh⟩
  · unfold GInst.SemInv at h2
    simp only [normAlg]
    have hid : decPair x.field.dec x.n (idMat x.field x.n, idMat x.field x.n) = 1 := by
      simp only [decPair, decMat_idMat hx.1]; rfl
    rcases hout : (liftRun layerA ssqA (oneInstG x)).2.1 with _ | w
    · exfalso
      rw [hout] at h2
      refine h2 ⟨1, x.FF.one_mem, ?_⟩
      change (estar x.n x.field.K 1 * 1 -
        decPair x.field.dec x.n (idMat x.field x.n, idMat x.field x.n) : E x.n x.field.K) ∈
          x.JJ ^ (2 * x.n * x.n + 2)
      rw [hid]
      convert zero_mem (x.JJ ^ (2 * x.n * x.n + 2)) using 1
      simp
      exact sub_self _
    · rw [hout] at h2
      have h2' : x.GensMod (2 * x.n * x.n + 2) (liftRun layerA ssqA (oneInstG x)).2.2 := h2.2
      obtain ⟨gs, hgs, hmem, hgen⟩ := h2'
      refine ⟨gs, hgs, fun u => ⟨fun hu => ?_, fun ⟨huF, huh⟩ => ?_⟩⟩
      · have hle : Subgroup.closure {v | v ∈ gs} ≤ unitaryGroupG x hx.2.2.1.star := by
          refine (Subgroup.closure_le (unitaryGroupG x hx.2.2.1.star)).2 fun v hv => ?_
          obtain ⟨hvF, hvh⟩ := hmem v hv
          rw [hJ, Submodule.mem_bot, sub_eq_zero] at hvh
          exact ⟨hvF, hvh⟩
        exact hle hu
      · obtain ⟨w, hw, hgw⟩ := hgen u huF (by rw [huh, sub_self]; exact zero_mem _)
        rw [hJ, Submodule.mem_bot, sub_eq_zero] at hgw
        have : u = w := Units.ext hgw
        rw [this]; exact hw

end Spec

end GroupIso.F2RepAlg
