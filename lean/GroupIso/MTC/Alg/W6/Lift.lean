import GroupIso.MTC.Alg.W6.Layer
import GroupIso.MTC.Alg.W6.Nil
import GroupIso.MTC.Alg.W6.Frame
import GroupIso.MTC.Alg.ArithPolyTime
import GroupIso.MTC.Semisimple
import GroupIso.Algo.Budget

/-!
# The norm equation through all radical layers

`thm:matrix-tuple-now`, the proof of `thm:matrix-tuple-now` after §4.2: solve `x^* x = h` modulo
`J = rad F` by `lem:semisimple-quotient`, then pass from layer `i` to layer `i + 1` by
`layer_step`, for `i = 1, …, 2n² + 1`; at `J^{2n² + 1} = 0` (`radF_pow_eq_bot`) the solution is
exact and the generators generate `U(F)` (`thm:matrix-tuple-now`). As the paper remarks (`linear:represented-algebra-outputs`), generators of `U(F)` are computed by running the construction with `h = 1`
(`oneInst`), which always has the solution `1`; the run with `h` gives the solution `x₀` or
`none`.

* `advance`: one layer, with the answer normalized and the generators cut to `genBound`;
  `stepL`, `liftRun`: the loop over the layers (`loopFuel`), started from the output of
  `lem:semisimple-quotient`; `normAlg`: the two runs.
* `advance_semInv`, `liftRun_semInv`: the state at layer `i` satisfies `SemInv i`.
* `normAlg_spec`, `normAlg_polyTime`, and `norm_coset` (moved here from `Norm.lean`): the norm
  equation with all its solutions, from `lem_semisimple_quotient` and `layer_step`.
-/

namespace GroupIso.W6MTC

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg ComputableInPolyTime

/-! ### Definitions -/

/-- A pair of `n × n` matrices in normal form. -/
def normPairL (F : FieldPres) (n : ℕ) (w : FPair) : FPair := (normMat F n w.1, normMat F n w.2)

variable (layerA : NormInst × ℕ × FPair × List FPair → Option FPair × List FPair)

/-- **One layer**: from the state `s` at layer `i` to layer `i + 1`, by `layerA`; the answer is
normalized and the generators are cut to `genBound` (which changes nothing on valid inputs). -/
def advance (x : NormInst) (i : ℕ) (s : Option FPair × List FPair) : Option FPair × List FPair :=
  s.1.elim (none, []) fun w =>
    ((layerA (x, i, w, s.2)).1.map (normPairL x.field x.n),
      ((layerA (x, i, w, s.2)).2.take x.genBound).map (normPairL x.field x.n))

/-- One step of the loop: the layer counter and the state. -/
def stepL (x : NormInst) (st : ℕ × (Option FPair × List FPair)) :
    ℕ × (Option FPair × List FPair) :=
  (st.1 + 1, advance layerA x st.1 st.2)

/-- The initial state at layer `2`: `lem:semisimple-quotient` (layer `1`) and one layer. -/
def initL (ssqA : SSQInst → SSQOut) (x : NormInst) : ℕ × (Option FPair × List FPair) :=
  (2, advance layerA x 1 (ssqA x.toSSQ))

/-- **The lifting through the layers** `2, …, 2n² + 2`. -/
def liftRun (ssqA : SSQInst → SSQOut) (x : NormInst) : ℕ × (Option FPair × List FPair) :=
  loopFuel (fun _ => false) (stepL layerA x) (2 * x.n * x.n) (initL layerA ssqA x)

/-- The instance with `h = 1`. -/
def oneInst (x : NormInst) : NormInst :=
  ⟨x.field, x.n, x.B, x.basis, (idMat x.field x.n, idMat x.field x.n), x.budget⟩

/-- **The norm equation with all its solutions**: the solution from the run with `h`, the
generators of `U(F)` from the run with `h = 1`. -/
def normAlg (ssqA : SSQInst → SSQOut) (x : NormInst) : Option FPair × List FPair :=
  ((liftRun layerA ssqA x).2.1, (liftRun layerA ssqA (oneInst x)).2.2)

/-! ### Correctness -/

namespace NormInst

variable (x : NormInst)

/-- The state at layer `i`: a solution modulo `J^i` with generators of `H_i` modulo `1 + J^i`,
or `none` when there is no solution modulo `J^i`. -/
def SemInv (i : ℕ) (s : Option FPair × List FPair) : Prop :=
  match s.1 with
  | none => ¬∃ y : (E x.n x.field.K)ˣ, (y : E x.n x.field.K) ∈ x.FF ∧
      estar x.n x.field.K y * y - x.hh ∈ x.JJ ^ i
  | some w => x.SolMod i w ∧ x.GensMod i s.2

end NormInst

section Spec

variable {x : NormInst}

theorem decPair_normPairL (hF : x.field.Valid) (w : FPair) :
    decPair x.field.dec x.n (normPairL x.field x.n w) = decPair x.field.dec x.n w := by
  simp only [normPairL, decPair, decMat_normMat hF]

theorem solMod_normPairL (hF : x.field.Valid) {i : ℕ} {w : FPair} (h : x.SolMod i w) :
    x.SolMod i (normPairL x.field x.n w) := by
  obtain ⟨y, hy, h1, h2⟩ := h
  exact ⟨y, by rw [decPair_normPairL hF]; exact hy, h1, h2⟩

theorem gensMod_normPairL (hF : x.field.Valid) {i : ℕ} {S : List FPair} (h : x.GensMod i S) :
    x.GensMod i (S.map (normPairL x.field x.n)) := by
  obtain ⟨gs, hgs, h1, h2⟩ := h
  refine ⟨gs, ?_, h1, h2⟩
  rw [List.forall₂_map_left_iff]
  exact hgs.imp fun l u h => by rw [decPair_normPairL hF]; exact h

variable {layerA}

/-- **One layer preserves the invariant** (`thm:matrix-tuple-now`). -/
theorem advance_semInv
    (hL : ∀ (x : NormInst) (i : ℕ) (w : FPair) (S : List FPair), x.Valid → 1 ≤ i →
      x.SolMod i w → x.GensMod i S → x.LayerSpec i (layerA (x, i, w, S)))
    (hx : x.Valid) {i : ℕ} (hi : 1 ≤ i) {s : Option FPair × List FPair} (hs : x.SemInv i s) :
    x.SemInv (i + 1) (advance layerA x i s) := by
  have hF := hx.1
  rcases s with ⟨_ | w, S⟩
  · intro ⟨y, hyF, hyh⟩
    exact hs ⟨y, hyF, radF_pow_succ_le i hi hyh⟩
  · obtain ⟨hw, hS⟩ := hs
    have hspec := hL x i w S hx hi hw hS
    simp only [advance, Option.elim]
    unfold NormInst.LayerSpec at hspec
    unfold NormInst.SemInv
    rcases hout : (layerA (x, i, w, S)).1 with _ | w'
    · rw [hout] at hspec
      exact hspec
    · rw [hout] at hspec
      obtain ⟨h1, h2, h3⟩ := hspec
      refine ⟨solMod_normPairL hF h1, ?_⟩
      rw [List.take_of_length_le h3]
      exact gensMod_normPairL hF h2

/-- The state after `lem:semisimple-quotient` satisfies the invariant at layer `1`. -/
theorem ssq_semInv {ssqA : SSQInst → SSQOut}
    (hS : ∀ y : SSQInst, y.ValidFq → y.SpecFq (ssqA y)) (hx : x.Valid) :
    x.SemInv 1 (ssqA x.toSSQ) := by
  have hspec := hS x.toSSQ ⟨hx.1, hx.2.1, hx.2.2.1⟩
  obtain ⟨hsol, gs, hgs, hmem, hgen⟩ := hspec
  unfold NormInst.SemInv
  rcases hout : (ssqA x.toSSQ).1 with _ | w
  · rw [hout] at hsol
    rw [pow_one]
    exact hsol
  · rw [hout] at hsol
    obtain ⟨y, hy, hyF, hyh⟩ := hsol
    refine ⟨⟨y, hy, hyF, by rw [pow_one]; exact hyh⟩, gs, hgs, fun u hu => ?_, fun g hg hgh => ?_⟩
    · rw [pow_one]; exact hmem u hu
    · rw [pow_one] at hgh ⊢; exact hgen g hg hgh

theorem stepL_iterate (hL : ∀ (x : NormInst) (i : ℕ) (w : FPair) (S : List FPair), x.Valid →
      1 ≤ i → x.SolMod i w → x.GensMod i S → x.LayerSpec i (layerA (x, i, w, S)))
    (hx : x.Valid) {ssqA : SSQInst → SSQOut}
    (hS : ∀ y : SSQInst, y.ValidFq → y.SpecFq (ssqA y)) (k : ℕ) :
    ((stepL layerA x)^[k] (initL layerA ssqA x)).1 = k + 2 ∧
      x.SemInv (k + 2) ((stepL layerA x)^[k] (initL layerA ssqA x)).2 := by
  induction k with
  | zero => exact ⟨rfl, advance_semInv hL hx le_rfl (ssq_semInv hS hx)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by simp only [stepL, h1], ?_⟩
    simp only [stepL]
    rw [h1]
    exact advance_semInv hL hx (by omega) h2

theorem liftRun_semInv (hL : ∀ (x : NormInst) (i : ℕ) (w : FPair) (S : List FPair), x.Valid →
      1 ≤ i → x.SolMod i w → x.GensMod i S → x.LayerSpec i (layerA (x, i, w, S)))
    (hx : x.Valid) {ssqA : SSQInst → SSQOut}
    (hS : ∀ y : SSQInst, y.ValidFq → y.SpecFq (ssqA y)) :
    x.SemInv (2 * x.n * x.n + 2) (liftRun layerA ssqA x).2 := by
  have h := (stepL_iterate hL hx hS (2 * x.n * x.n)).2
  have e : liftRun layerA ssqA x = (stepL layerA x)^[2 * x.n * x.n] (initL layerA ssqA x) := by
    rw [liftRun, loopFuel_eq_iterate]
    rfl
  rw [e]
  exact h

/-- The instance with `h = 1` is valid. -/
theorem oneInst_valid (hx : x.Valid) : (oneInst x).Valid := by
  have hF := hx.1
  obtain ⟨-, h2, hv, hb⟩ := hx
  have h1 : decPair x.field.dec x.n (idMat x.field x.n, idMat x.field x.n) = 1 := by
    simp only [decPair, decMat_idMat hF]; rfl
  refine ⟨hF, h2, ⟨fun M hM => ?_, hv.basis_li, hv.basis_span, ?_, ?_, ?_⟩, hb⟩
  · simp only [oneInst, NormInst.toSSQ, List.mem_append, List.mem_cons, List.not_mem_nil,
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

/-- `J^{2n² + 2} = 0` (`radF_pow_eq_bot`). -/
theorem JJ_pow_eq_bot (hx : x.Valid) : x.JJ ^ (2 * x.n * x.n + 2) = ⊥ := by
  have := Fact.mk hx.1.irreducible
  have := Fact.mk hx.1.prime
  have h := radF_pow_le_pow (B := decTuple x.field.dec x.n x.B x.B.length) (2 * x.n * x.n + 1)
    (by omega) 1
  rw [radF_pow_eq_bot] at h
  exact le_bot_iff.1 h

/-- The unitary group `U(F) = {u ∈ F^× : u^* u = 1}`. -/
def unitaryGroup (x : NormInst) : Subgroup (E x.n x.field.K)ˣ where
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
    · rw [hinv]; exact estar_mem_FAlg ha.1
    · rw [hinv, (estar x.n x.field.K).invol, ← hinv]; exact a.mul_inv

/-- **Correctness of the lifting** (`thm:matrix-tuple-now`, `linear:represented-algebra-outputs`). -/
theorem normAlg_spec (hL : ∀ (x : NormInst) (i : ℕ) (w : FPair) (S : List FPair), x.Valid →
      1 ≤ i → x.SolMod i w → x.GensMod i S → x.LayerSpec i (layerA (x, i, w, S)))
    {ssqA : SSQInst → SSQOut} (hS : ∀ y : SSQInst, y.ValidFq → y.SpecFq (ssqA y))
    (hx : x.Valid) : x.Spec (normAlg layerA ssqA x) := by
  have hJ := JJ_pow_eq_bot hx
  have hx1 := oneInst_valid hx
  have h1 := liftRun_semInv hL hx hS
  have h2 := liftRun_semInv hL hx1 hS
  refine ⟨?_, ?_⟩
  · unfold NormInst.SemInv at h1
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
  · unfold NormInst.SemInv at h2
    simp only [normAlg]
    have hid : decPair x.field.dec x.n (idMat x.field x.n, idMat x.field x.n) = 1 := by
      simp only [decPair, decMat_idMat hx.1]; rfl
    rcases hout : (liftRun layerA ssqA (oneInst x)).2.1 with _ | w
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
      have h2' : x.GensMod (2 * x.n * x.n + 2) (liftRun layerA ssqA (oneInst x)).2.2 := h2.2
      obtain ⟨gs, hgs, hmem, hgen⟩ := h2'
      refine ⟨gs, hgs, fun u => ⟨fun hu => ?_, fun ⟨huF, huh⟩ => ?_⟩⟩
      · have hle : Subgroup.closure {v | v ∈ gs} ≤ unitaryGroup x := by
          refine (Subgroup.closure_le (unitaryGroup x)).2 fun v hv => ?_
          obtain ⟨hvF, hvh⟩ := hmem v hv
          rw [hJ, Submodule.mem_bot, sub_eq_zero] at hvh
          exact ⟨hvF, hvh⟩
        exact hle hu
      · obtain ⟨w, hw, hgw⟩ := hgen u huF (by rw [huh, sub_self]; exact zero_mem _)
        rw [hJ, Submodule.mem_bot, sub_eq_zero] at hgw
        have : u = w := Units.ext hgw
        rw [this]; exact hw

end Spec

/-! ### Polynomial time -/

section PolyTime

theorem NormInst.equivTuple_polyTime :
    ComputableInPolyTime NormInst.equivTuple NormInst.enc NormInst.encTuple :=
  ComputableInPolyTime.of_eq fun _ => by rw [NormInst.enc, encOfEquiv_apply]

/-- The encoding of `(x, i, s)`. -/
noncomputable abbrev encAdvIn : NormInst × ℕ × (Option FPair × List FPair) ↪ List Bool :=
  encPair NormInst.enc (encPair encUnary SSQInst.encOut)

theorem normPairL_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × FPair => normPairL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair MTC.encField (encPair encUnary encFPair)) encFPair := by
  unfold normPairL
  fun_prop

variable {γ : Type} {encG : γ ↪ List Bool}

theorem field_p_polyTime {f : γ → NormInst} (hf : ComputableInPolyTime f encG NormInst.enc) :
    ComputableInPolyTime (fun z => (f z).field.p) encG encUnary :=
  (fst _ _).fst'.comp (NormInst.equivTuple_polyTime.comp hf)

theorem field_poly_polyTime {f : γ → NormInst} (hf : ComputableInPolyTime f encG NormInst.enc) :
    ComputableInPolyTime (fun z => (f z).field.poly) encG (encList encUnary) :=
  (fst _ _).snd'.comp (NormInst.equivTuple_polyTime.comp hf)

theorem n_polyTime {f : γ → NormInst} (hf : ComputableInPolyTime f encG NormInst.enc) :
    ComputableInPolyTime (fun z => (f z).n) encG encUnary :=
  (snd _ _).fst'.comp (NormInst.equivTuple_polyTime.comp hf)

theorem genBound_polyTime {f : γ → NormInst} (hf : ComputableInPolyTime f encG NormInst.enc) :
    ComputableInPolyTime (fun z => (f z).genBound) encG encUnary := by
  have hn := n_polyTime hf
  have hd := FqLA.deg_polyTime (field_poly_polyTime hf)
  have h := unary_mul' (unary_mul' (unary_mul' (const 2) hn) hn) hd
  exact h

variable {layerA}

theorem advance_polyTime (hLA : ComputableInPolyTime layerA encLayerIn SSQInst.encOut) :
    ComputableInPolyTime (fun z : NormInst × ℕ × (Option FPair × List FPair) =>
      advance layerA z.1 z.2.1 z.2.2) encAdvIn SSQInst.encOut := by
  have hz : ComputableInPolyTime (fun q : (NormInst × ℕ × (Option FPair × List FPair)) × FPair =>
      q.1.1) (encPair encAdvIn encFPair) NormInst.enc := (fst _ _).fst'
  have hcall : ComputableInPolyTime (fun q : (NormInst × ℕ × (Option FPair × List FPair)) × FPair =>
      layerA (q.1.1, q.1.2.1, q.2, q.1.2.2.2)) (encPair encAdvIn encFPair) SSQInst.encOut :=
    hLA.comp (g := fun q : (NormInst × ℕ × (Option FPair × List FPair)) × FPair =>
      (q.1.1, q.1.2.1, q.2, q.1.2.2.2))
      (hz.prod ((fst _ _).snd'.fst'.prod ((snd _ _).prod (fst _ _).snd'.snd'.snd')))
  have hnp : ComputableInPolyTime
      (fun r : ((NormInst × ℕ × (Option FPair × List FPair)) × FPair) × FPair =>
        normPairL r.1.1.1.field r.1.1.1.n r.2)
      (encPair (encPair encAdvIn encFPair) encFPair) encFPair := by
    have hz' : ComputableInPolyTime
        (fun r : ((NormInst × ℕ × (Option FPair × List FPair)) × FPair) × FPair => r.1.1.1)
        (encPair (encPair encAdvIn encFPair) encFPair) NormInst.enc := (fst _ _).fst'.fst'
    have h := normPairL_polyTime.comp
      (g := fun r : ((NormInst × ℕ × (Option FPair × List FPair)) × FPair) × FPair =>
        ((r.1.1.1.field.p, r.1.1.1.field.poly), r.1.1.1.n, r.2))
      (((field_p_polyTime hz').prod (field_poly_polyTime hz')).prod ((n_polyTime hz').prod
        (snd _ _)))
    exact h
  have h1 := optionMapWithInput (f := fun (q : (NormInst × ℕ × (Option FPair × List FPair)) × FPair)
    w => normPairL q.1.1.field q.1.1.n w) ((fst _ _).comp hcall) hnp
  have htake := listTakeWithInput ((snd _ _).comp hcall) (genBound_polyTime hz)
  have h2 := mapWithInput (f := fun (q : (NormInst × ℕ × (Option FPair × List FPair)) × FPair)
    w => normPairL q.1.1.field q.1.1.n w) htake hnp
  have hbody : ComputableInPolyTime
      (fun q : (NormInst × ℕ × (Option FPair × List FPair)) × FPair =>
        ((layerA (q.1.1, q.1.2.1, q.2, q.1.2.2.2)).1.map (normPairL q.1.1.field q.1.1.n),
          ((layerA (q.1.1, q.1.2.1, q.2, q.1.2.2.2)).2.take q.1.1.genBound).map
            (normPairL q.1.1.field q.1.1.n)))
      (encPair encAdvIn encFPair) SSQInst.encOut := h1.prod h2
  unfold advance
  exact optionElimWithInput (snd _ _).snd'.fst' (const (none, [])) hbody

/-- The states produced by `advance`: normalized entries, at most `genBound` generators. -/
def NF (x : NormInst) (s : Option FPair × List FPair) : Prop :=
  (∀ w, s.1 = some w → ∃ w', w = normPairL x.field x.n w') ∧ s.2.length ≤ x.genBound ∧
    ∀ g ∈ s.2, ∃ w', g = normPairL x.field x.n w'

theorem advance_NF (x : NormInst) (i : ℕ) (s : Option FPair × List FPair) :
    NF x (advance layerA x i s) := by
  rcases s with ⟨_ | w, S⟩
  · exact ⟨fun w h => by simp [advance] at h, by simp [advance], by simp [advance]⟩
  · refine ⟨fun w' h => ?_, ?_, fun g hg => ?_⟩
    · simp only [advance, Option.elim, Option.map_eq_some_iff] at h
      obtain ⟨a, -, rfl⟩ := h
      exact ⟨a, rfl⟩
    · simp only [advance, Option.elim, List.length_map]
      exact List.length_take_le _ _
    · simp only [advance, Option.elim, List.mem_map] at hg
      obtain ⟨a, -, rfl⟩ := hg
      exact ⟨a, rfl⟩

/-- The size of a normalized `n × n` matrix. -/
def matB (x : NormInst) : ℕ :=
  x.n * (2 * (x.n * (2 * ((x.field.poly.length - 1) * (2 * x.field.p + 1)) + 1)) + 1)

theorem length_encFPair_normPairL (x : NormInst) (w : FPair) :
    (encFPair (normPairL x.field x.n w)).length ≤ 3 * matB x + 1 := by
  have h1 : (MTC.encFMat (normMat x.field x.n w.1)).length ≤ matB x :=
    length_encFMat_normMat x.field x.n w.1
  have h2 : (MTC.encFMat (normMat x.field x.n w.2)).length ≤ matB x :=
    length_encFMat_normMat x.field x.n w.2
  simp only [normPairL, length_encPair]
  omega

/-- The size bound of the states. -/
def stateB (x : NormInst) : ℕ :=
  2 * (2 * x.n * x.n + 2) + 1 + (2 * (3 * matB x + 2) + 1 + x.genBound * (2 * (3 * matB x + 1) + 1))

theorem length_encState_le (x : NormInst) {k : ℕ} (hk : k ≤ 2 * x.n * x.n)
    {st : ℕ × (Option FPair × List FPair)} (h1 : st.1 = k + 2) (h2 : NF x st.2) :
    (encPair encUnary SSQInst.encOut st).length ≤ stateB x := by
  obtain ⟨hw, hlen, hg⟩ := h2
  have ho : (encOption encFPair st.2.1).length ≤ 3 * matB x + 2 := by
    rcases hst : st.2.1 with _ | w
    · simp
    · obtain ⟨w', rfl⟩ := hw w hst
      simp only [encOption_some, List.length_cons]
      have := length_encFPair_normPairL x w'
      omega
  have hl : (encList encFPair st.2.2).length ≤ st.2.2.length * (2 * (3 * matB x + 1) + 1) :=
    length_encList_le encFPair st.2.2 fun g hgm => by
      obtain ⟨w', rfl⟩ := hg g hgm
      exact length_encFPair_normPairL x w'
  have hl' : st.2.2.length * (2 * (3 * matB x + 1) + 1) ≤
      x.genBound * (2 * (3 * matB x + 1) + 1) := Nat.mul_le_mul_right _ hlen
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  unfold stateB
  omega

theorem le_length_enc_n (x : NormInst) : x.n ≤ (NormInst.enc x).length := by
  rw [NormInst.enc, encOfEquiv_apply]
  refine le_trans ?_ (length_le_encPair_right _ _ _)
  refine le_trans ?_ (length_le_encPair_left _ _ _)
  simp [NormInst.equivTuple]

theorem le_length_enc_p (x : NormInst) : x.field.p ≤ (NormInst.enc x).length := by
  rw [NormInst.enc, encOfEquiv_apply]
  refine le_trans ?_ (length_le_encPair_left _ _ _)
  refine le_trans ?_ (length_le_encPair_left _ _ _)
  simp [NormInst.equivTuple]

theorem le_length_enc_poly (x : NormInst) : x.field.poly.length ≤ (NormInst.enc x).length := by
  rw [NormInst.enc, encOfEquiv_apply]
  refine le_trans ?_ (length_le_encPair_left _ _ _)
  refine le_trans ?_ (length_le_encPair_right _ _ _)
  exact length_le_length_encList _ _

theorem stateB_polyBounded :
    PolyBounded (fun x : NormInst => (NormInst.enc x).length) stateB := by
  have hn : PolyBounded (fun x : NormInst => (NormInst.enc x).length) (fun x => x.n) :=
    PolyBounded.self.mono le_length_enc_n
  have hp : PolyBounded (fun x : NormInst => (NormInst.enc x).length) (fun x => x.field.p) :=
    PolyBounded.self.mono le_length_enc_p
  have hl : PolyBounded (fun x : NormInst => (NormInst.enc x).length)
      (fun x => x.field.poly.length) := PolyBounded.self.mono le_length_enc_poly
  have hd : PolyBounded (fun x : NormInst => (NormInst.enc x).length)
      (fun x => x.field.poly.length - 1) := PolyBounded.mono hl fun _ => Nat.sub_le _ _
  have hm : PolyBounded (fun x : NormInst => (NormInst.enc x).length) matB := by
    unfold matB
    exact hn.mul (((PolyBounded.const 2).mul (hn.mul (((PolyBounded.const 2).mul
      (hd.mul (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1))
  have hg : PolyBounded (fun x : NormInst => (NormInst.enc x).length) NormInst.genBound := by
    unfold NormInst.genBound FieldPres.deg
    exact (((PolyBounded.const 2).mul hn).mul hn).mul hd
  unfold stateB
  exact (((PolyBounded.const 2).mul ((((PolyBounded.const 2).mul hn).mul hn).add
    (PolyBounded.const 2))).add (PolyBounded.const 1)).add
    ((((PolyBounded.const 2).mul (((PolyBounded.const 3).mul hm).add (PolyBounded.const 2))).add
      (PolyBounded.const 1)).add (hg.mul (((PolyBounded.const 2).mul
        (((PolyBounded.const 3).mul hm).add (PolyBounded.const 1))).add (PolyBounded.const 1))))

theorem stepL_polyTime (hLA : ComputableInPolyTime layerA encLayerIn SSQInst.encOut) :
    ComputableInPolyTime (fun p : NormInst × (ℕ × (Option FPair × List FPair)) =>
      stepL layerA p.1 p.2) (encPair NormInst.enc (encPair encUnary SSQInst.encOut))
      (encPair encUnary SSQInst.encOut) := by
  have ha := advance_polyTime hLA
  exact (unary_succ.comp (snd _ _).fst').prod ha

theorem initL_polyTime (hLA : ComputableInPolyTime layerA encLayerIn SSQInst.encOut)
    {ssqA : SSQInst → SSQOut} (hS : ComputableInPolyTime ssqA SSQInst.enc SSQInst.encOut) :
    ComputableInPolyTime (initL layerA ssqA) NormInst.enc (encPair encUnary SSQInst.encOut) := by
  have hT := NormInst.equivTuple_polyTime
  have hssq : ComputableInPolyTime (fun x : NormInst => x.toSSQ) NormInst.enc SSQInst.enc := by
    have hs : ComputableInPolyTime SSQInst.equivTuple.symm
        (encPair MTC.encField (encPair encUnary (encPair (encList encFMat)
          (encPair (encList encFPair) encFPair)))) SSQInst.enc :=
      ComputableInPolyTime.of_eq fun _ => by
        rw [SSQInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
    have htup : ComputableInPolyTime (fun t : NormInst.Tuple =>
        ((t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1) : SSQInst.Tuple)) NormInst.encTuple
        (encPair MTC.encField (encPair encUnary (encPair (encList encFMat)
          (encPair (encList encFPair) encFPair)))) :=
      (fst _ _).prod ((snd _ _).fst'.prod ((snd _ _).snd'.fst'.prod ((snd _ _).snd'.snd'.fst'.prod
        (snd _ _).snd'.snd'.snd'.fst')))
    have e : (fun x : NormInst => x.toSSQ) = fun x => SSQInst.equivTuple.symm
        ((fun t : NormInst.Tuple => ((t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1) : SSQInst.Tuple))
          (NormInst.equivTuple x)) := rfl
    rw [e]
    exact hs.comp (htup.comp hT)
  have ha := (advance_polyTime hLA).comp (g := fun x : NormInst => (x, 1, ssqA x.toSSQ))
    (ComputableInPolyTime.id'.prod ((const 1).prod (hS.comp hssq)))
  have e : initL layerA ssqA = fun x => (2, advance layerA x 1 (ssqA x.toSSQ)) := rfl
  rw [e]
  exact (const 2).prod ha

theorem liftRun_polyTime (hLA : ComputableInPolyTime layerA encLayerIn SSQInst.encOut)
    {ssqA : SSQInst → SSQOut} (hS : ComputableInPolyTime ssqA SSQInst.enc SSQInst.encOut) :
    ComputableInPolyTime (liftRun layerA ssqA) NormInst.enc (encPair encUnary SSQInst.encOut) := by
  have hbudget : ComputableInPolyTime (fun x : NormInst => 2 * x.n * x.n) NormInst.enc encUnary :=
    unary_mul' (unary_mul' (const 2) (n_polyTime ComputableInPolyTime.id'))
      (n_polyTime ComputableInPolyTime.id')
  have hloop := GroupIso.loopFuelWith_spec (encPar := NormInst.enc)
    (encState := encPair encUnary SSQInst.encOut) (par := fun x : NormInst => x)
    (budget := fun x => 2 * x.n * x.n) (init := initL layerA ssqA)
    (done := fun _ _ => false) (step := stepL layerA)
    ComputableInPolyTime.id' hbudget (initL_polyTime hLA hS) (const false) (stepL_polyTime hLA)
    (fun _ => False) (fun x k st => st.1 = k + 2 ∧ NF x st.2) (fun _ _ => 0)
    (fun x => ⟨rfl, advance_NF x 1 _⟩)
    (fun x k st _ hs _ => ⟨by simp only [stepL, hs.1], advance_NF x st.1 st.2⟩)
    (fun _ h => h.elim) (fun _ _ _ h => h.elim) stateB_polyBounded
    (fun x k st hk hs => length_encState_le x hk hs.1 hs.2)
  exact hloop.1

end PolyTime

/-- **The norm equation with all its solutions** (`thm:matrix-tuple-now`), from
`lem:semisimple-quotient` and the one-layer step `layer_step` (proved). Formerly stated as an
algorithmic sub-step in `Norm.lean`. -/
theorem norm_coset : ∃ alg : NormInst → Option FPair × List FPair,
    ComputableInPolyTime alg NormInst.enc SSQInst.encOut ∧
      ∀ x : NormInst, x.Valid → x.Spec (alg x) := by
  obtain ⟨ssqA, hsPT, hsS⟩ := lem_semisimple_quotient
  obtain ⟨layerA, hlPT, hlS⟩ := layer_step
  have hone : ComputableInPolyTime oneInst NormInst.enc NormInst.enc := by
    have hs : ComputableInPolyTime NormInst.equivTuple.symm NormInst.encTuple NormInst.enc :=
      ComputableInPolyTime.of_eq fun _ => by
        rw [NormInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
    have hT := NormInst.equivTuple_polyTime
    have hp : ComputableInPolyTime (fun t : NormInst.Tuple => t.1.1) NormInst.encTuple encUnary :=
      (fst _ _).fst'
    have hpoly : ComputableInPolyTime (fun t : NormInst.Tuple => t.1.2) NormInst.encTuple
        (encList encUnary) := (fst _ _).snd'
    have hn : ComputableInPolyTime (fun t : NormInst.Tuple => t.2.1) NormInst.encTuple encUnary :=
      (snd _ _).fst'
    have hid := idMat_polyTime' (p := fun t : NormInst.Tuple => t.1.1) (poly := fun t => t.1.2)
      hp hpoly hn
    have htup : ComputableInPolyTime (fun t : NormInst.Tuple =>
        ((t.1, t.2.1, t.2.2.1, t.2.2.2.1, (idMat ⟨t.1.1, t.1.2⟩ t.2.1, idMat ⟨t.1.1, t.1.2⟩ t.2.1),
          t.2.2.2.2.2) : NormInst.Tuple)) NormInst.encTuple NormInst.encTuple :=
      (fst _ _).prod ((snd _ _).fst'.prod ((snd _ _).snd'.fst'.prod ((snd _ _).snd'.snd'.fst'.prod
        ((hid.prod hid).prod (snd _ _).snd'.snd'.snd'.snd'))))
    have e : oneInst = fun x => NormInst.equivTuple.symm ((fun t : NormInst.Tuple =>
        ((t.1, t.2.1, t.2.2.1, t.2.2.2.1, (idMat ⟨t.1.1, t.1.2⟩ t.2.1, idMat ⟨t.1.1, t.1.2⟩ t.2.1),
          t.2.2.2.2.2) : NormInst.Tuple)) (NormInst.equivTuple x)) := rfl
    rw [e]
    exact hs.comp (htup.comp hT)
  have hrun := liftRun_polyTime hlPT hsPT
  refine ⟨normAlg layerA ssqA, ?_, fun x hx => normAlg_spec hlS hsS hx⟩
  exact ((snd _ _).fst'.comp hrun).prod ((snd _ _).snd'.comp (hrun.comp hone))

end GroupIso.W6MTC
