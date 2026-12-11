import GroupIso.Deg2.W5Cl.OddMTC.Alg
import GroupIso.MTC.Alg.W6.Glue

/-!
# Polynomial time of the odd lifting algorithm

* `linMat_polyTime`, `newtonL_polyTime`, …: the list operations.
* `newtonRunT_polyTime`: `2n²` Newton steps (`loopFuel`, with states in normal form).
* `layRun_polyTime`: the layer loop (`loopFuel`; states are at most `2n²` normalized pairs and the
  collected list grows by at most `2n²` pairs per step).
* `oddNormAlg_polyTime`.
-/

namespace GroupIso.W7ClOdd

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC
  GroupIso.FqLA ComputableInPolyTime

/-! ### List operations -/

theorem linMat_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × ℕ × FMat × ℕ × FMat =>
      linMat ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (encPair FqLA.encField (encPair encUnary (encPair encUnary (encPair encFMat
      (encPair encUnary encFMat))))) encFMat := by
  unfold linMat
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {poly : α → List ℕ}
  (hp : ComputableInPolyTime p encIn encUnary)
  (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
include hp hpoly

@[fun_prop]
theorem linMat_polyTime' {n a b : α → ℕ} {A B : α → FMat}
    (hn : ComputableInPolyTime n encIn encUnary) (ha : ComputableInPolyTime a encIn encUnary)
    (hA : ComputableInPolyTime A encIn encFMat) (hb : ComputableInPolyTime b encIn encUnary)
    (hB : ComputableInPolyTime B encIn encFMat) :
    ComputableInPolyTime (fun x => linMat ⟨p x, poly x⟩ (n x) (a x) (A x) (b x) (B x)) encIn
      encFMat :=
  linMat_polyTime.comp (g := fun x => ((p x, poly x), n x, a x, A x, b x, B x))
    ((hp.prod hpoly).prod (hn.prod (ha.prod (hA.prod (hb.prod hB)))))

end Compositional

/-- The parameters of the Newton step: `((p, poly), n, h⁻¹, h)`. -/
abbrev NPar : Type := (ℕ × List ℕ) × ℕ × FPair × FPair

/-- The encoding of the parameters. -/
abbrev encNPar : NPar ↪ List Bool := encPair FqLA.encField (encPair encUnary (encPair encFPair encFPair))

theorem newtonL_polyTime : ComputableInPolyTime
    (fun z : NPar × FPair => newtonL ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2)
    (encPair encNPar encFPair) encFPair := by
  unfold newtonL linPair mulPairL starPairL
  dsimp only
  fun_prop

/-- The size bound of a normalized `n × n` matrix. -/
def mbF (F : FieldPres) (n : ℕ) : ℕ :=
  n * (2 * (n * (2 * ((F.poly.length - 1) * (2 * F.p + 1)) + 1)) + 1)

theorem length_encFMat_linMat (F : FieldPres) (n a : ℕ) (A : FMat) (b : ℕ) (B : FMat) :
    (encFMat (linMat F n a A b B)).length ≤ mbF F n := by
  refine length_encFMat_le F n _ (by simp [linMat]) fun r hr => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  exact ⟨_, rfl⟩

theorem length_encFPair_linPair (F : FieldPres) (n a : ℕ) (w : FPair) (b : ℕ) (w' : FPair) :
    (encFPair (linPair F n a w b w')).length ≤ 3 * mbF F n + 1 := by
  have h1 : (MTC.encFMat (linMat F n a w.1 b w'.1)).length ≤ mbF F n :=
    length_encFMat_linMat F n a w.1 b w'.1
  have h2 : (MTC.encFMat (linMat F n a w.2 b w'.2)).length ≤ mbF F n :=
    length_encFMat_linMat F n a w.2 b w'.2
  simp only [linPair, length_encPair]
  omega

/-- `newtonRun` on packed arguments `(((p, poly), n, h⁻¹, h), x₀, fuel)`. -/
def newtonRunT (t : NPar × FPair × ℕ) : FPair :=
  newtonRun ⟨t.1.1.1, t.1.1.2⟩ t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2.1 t.2.2

/-- The encoding of the packed arguments. -/
abbrev encNRun : NPar × FPair × ℕ ↪ List Bool := encPair encNPar (encPair encFPair encUnary)

theorem le_length_encNRun_p (t : NPar × FPair × ℕ) : t.1.1.1 ≤ (encNRun t).length := by
  refine le_trans ?_ (length_le_encPair_left _ _ _)
  refine le_trans ?_ (length_le_encPair_left _ _ _)
  refine le_trans ?_ (length_le_encPair_left _ _ _)
  simp

theorem le_length_encNRun_poly (t : NPar × FPair × ℕ) : t.1.1.2.length ≤ (encNRun t).length := by
  refine le_trans ?_ (length_le_encPair_left _ _ _)
  refine le_trans ?_ (length_le_encPair_left _ _ _)
  refine le_trans ?_ (length_le_encPair_right _ _ _)
  exact length_le_length_encList _ _

theorem le_length_encNRun_n (t : NPar × FPair × ℕ) : t.1.2.1 ≤ (encNRun t).length := by
  refine le_trans ?_ (length_le_encPair_left _ _ _)
  refine le_trans ?_ (length_le_encPair_right _ _ _)
  refine le_trans ?_ (length_le_encPair_left _ _ _)
  simp

theorem le_length_encNRun_x (t : NPar × FPair × ℕ) :
    (encFPair t.2.1).length ≤ (encNRun t).length := by
  refine le_trans ?_ (length_le_encPair_right _ _ _)
  exact length_le_encPair_left _ _ _

theorem newtonRunT_polyTime : ComputableInPolyTime newtonRunT encNRun encFPair := by
  have hsize : PolyBounded (fun t : NPar × FPair × ℕ => (encNRun t).length)
      (fun t => (encFPair t.2.1).length + (3 * mbF ⟨t.1.1.1, t.1.1.2⟩ t.1.2.1 + 1)) := by
    have hn : PolyBounded (fun t : NPar × FPair × ℕ => (encNRun t).length) (fun t => t.1.2.1) :=
      PolyBounded.self.mono le_length_encNRun_n
    have hp : PolyBounded (fun t : NPar × FPair × ℕ => (encNRun t).length) (fun t => t.1.1.1) :=
      PolyBounded.self.mono le_length_encNRun_p
    have hl : PolyBounded (fun t : NPar × FPair × ℕ => (encNRun t).length)
        (fun t => t.1.1.2.length - 1) :=
      PolyBounded.self.mono fun t => (Nat.sub_le _ _).trans (le_length_encNRun_poly t)
    have hx : PolyBounded (fun t : NPar × FPair × ℕ => (encNRun t).length)
        (fun t => (encFPair t.2.1).length) := PolyBounded.self.mono le_length_encNRun_x
    unfold mbF
    exact hx.add (((PolyBounded.const 3).mul (hn.mul (((PolyBounded.const 2).mul (hn.mul
      (((PolyBounded.const 2).mul (hl.mul (((PolyBounded.const 2).mul hp).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1)))).add (PolyBounded.const 1)))).add
          (PolyBounded.const 1))
  have hloop := GroupIso.loopFuelWith_spec (encPar := encNPar) (encState := encFPair)
    (par := fun t : NPar × FPair × ℕ => t.1) (budget := fun t => t.2.2) (init := fun t => t.2.1)
    (done := fun _ _ => false)
    (step := fun z w => newtonL ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2.1 z.2.2.2 w)
    (fst _ _) (snd _ _).snd' (snd _ _).fst' (const false) newtonL_polyTime
    (fun _ => False)
    (fun t _ s => s = t.2.1 ∨ (encFPair s).length ≤ 3 * mbF ⟨t.1.1.1, t.1.1.2⟩ t.1.2.1 + 1)
    (fun _ _ => 0) (fun _ => Or.inl rfl)
    (fun t _ s _ _ _ => Or.inr (length_encFPair_linPair _ _ _ _ _ _))
    (fun _ h => h.elim) (fun _ _ _ h => h.elim) hsize
    (fun t _ s _ hs => by
      rcases hs with rfl | hs
      · exact Nat.le_add_right _ _
      · exact hs.trans (Nat.le_add_left _ _))
  exact hloop.1

/-! ### The layers -/

theorem pairToVec_polyTime : ComputableInPolyTime (fun z : ℕ × FPair => pairToVec z.1 z.2)
    (encPair encUnary encFPair) encFVec := by
  unfold pairToVec
  polytime

theorem basisP_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ × List FPair => basisP ⟨z.1.1, z.1.2⟩ z.2.1 z.2.2)
    (encPair FqLA.encField (encPair encUnary (encList encFPair))) (encList encFPair) := by
  have hp : ComputableInPolyTime (fun z : (ℕ × List ℕ) × ℕ × List FPair => z.1.1)
      (encPair FqLA.encField (encPair encUnary (encList encFPair))) encUnary := (fst _ _).fst'
  have hpoly : ComputableInPolyTime (fun z : (ℕ × List ℕ) × ℕ × List FPair => z.1.2)
      (encPair FqLA.encField (encPair encUnary (encList encFPair))) (encList encUnary) :=
    (fst _ _).snd'
  have hn : ComputableInPolyTime (fun z : (ℕ × List ℕ) × ℕ × List FPair => z.2.1)
      (encPair FqLA.encField (encPair encUnary (encList encFPair))) encUnary := (snd _ _).fst'
  have hws : ComputableInPolyTime (fun z : (ℕ × List ℕ) × ℕ × List FPair => z.2.2)
      (encPair FqLA.encField (encPair encUnary (encList encFPair))) (encList encFPair) :=
    (snd _ _).snd'
  have hD := unary_add' (unary_mul' hn hn) (unary_mul' hn hn)
  have hvs : ComputableInPolyTime (fun z : (ℕ × List ℕ) × ℕ × List FPair =>
      z.2.2.map (pairToVec z.2.1))
      (encPair FqLA.encField (encPair encUnary (encList encFPair))) (encList encFVec) :=
    mapWithInput (f := fun (z : (ℕ × List ℕ) × ℕ × List FPair) w => pairToVec z.2.1 w) hws
      (pairToVec_polyTime.comp (g := fun q : ((ℕ × List ℕ) × ℕ × List FPair) × FPair =>
        (q.1.2.1, q.2)) ((fst _ _).snd'.fst'.prod (snd _ _)))
  have hsb := spanBasis_polyTime' hp hpoly hD hvs
  have htake := listTakeWithInput hsb hD
  have hf : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ × List FPair) × FVec =>
      normPairL ⟨q.1.1.1, q.1.1.2⟩ q.1.2.1 (vecToPair q.1.2.1 q.2))
      (encPair (encPair FqLA.encField (encPair encUnary (encList encFPair))) encFVec) encFPair :=
    normPairL_polyTime.comp (g := fun q : ((ℕ × List ℕ) × ℕ × List FPair) × FVec =>
      (q.1.1, q.1.2.1, vecToPair q.1.2.1 q.2))
      ((fst _ _).fst'.prod ((fst _ _).snd'.fst'.prod (vecToPair_polyTime.comp
        (g := fun q : ((ℕ × List ℕ) × ℕ × List FPair) × FVec => (q.1.2.1, q.2))
        ((fst _ _).snd'.fst'.prod (snd _ _)))))
  exact mapWithInput htake hf

theorem prodsP_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × ℕ) × List FPair × List FPair =>
      prodsP ⟨z.1.1.1, z.1.1.2⟩ z.1.2 z.2.1 z.2.2)
    (encPair (encPair FqLA.encField encUnary) (encPair (encList encFPair) (encList encFPair)))
    (encList encFPair) := by
  unfold prodsP
  have hmul : ComputableInPolyTime (fun q : ((((ℕ × List ℕ) × ℕ) × List FPair × List FPair) ×
      FPair) × FPair => mulPairL ⟨q.1.1.1.1.1, q.1.1.1.1.2⟩ q.1.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair FqLA.encField encUnary)
        (encPair (encList encFPair) (encList encFPair))) encFPair) encFPair) encFPair := by
    unfold mulPairL
    fun_prop
  have hinner : ComputableInPolyTime (fun q : (((ℕ × List ℕ) × ℕ) × List FPair × List FPair) ×
      FPair => q.1.2.2.map fun r => mulPairL ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.1.2 q.2 r)
      (encPair (encPair (encPair FqLA.encField encUnary)
        (encPair (encList encFPair) (encList encFPair))) encFPair) (encList encFPair) :=
    mapWithInput (f := fun (q : (((ℕ × List ℕ) × ℕ) × List FPair × List FPair) × FPair) r =>
      mulPairL ⟨q.1.1.1.1, q.1.1.1.2⟩ q.1.1.2 q.2 r) (fst _ _).snd'.snd' hmul
  exact flatMapWithInput (snd _ _).fst' hinner

/-! ### Projections of instances -/

theorem toSSQ_polyTime : ComputableInPolyTime NormInst.toSSQ NormInst.enc SSQInst.enc := by
  have hT := NormInst.equivTuple_polyTime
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
  have e : NormInst.toSSQ = fun x => SSQInst.equivTuple.symm
      ((fun t : NormInst.Tuple => ((t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1) : SSQInst.Tuple))
        (NormInst.equivTuple x)) := rfl
  rw [e]
  exact hs.comp (htup.comp hT)

section Proj

variable {γ : Type} {encG : γ ↪ List Bool} {f : γ → NormInst}
  (hf : ComputableInPolyTime f encG NormInst.enc)
include hf

theorem basis_polyTime : ComputableInPolyTime (fun z => (f z).basis) encG (encList encFPair) :=
  (snd _ _).snd'.snd'.fst'.comp (NormInst.equivTuple_polyTime.comp hf)

theorem h_polyTime : ComputableInPolyTime (fun z => (f z).h) encG encFPair :=
  (snd _ _).snd'.snd'.snd'.fst'.comp (NormInst.equivTuple_polyTime.comp hf)

end Proj

/-! ### The radical and the layer loop -/

theorem radL_polyTime {radA : AlgInst → List FMat}
    (hradA : ComputableInPolyTime radA AlgInst.enc AlgInst.encMats) :
    ComputableInPolyTime (radL radA) NormInst.enc (encList encFPair) := by
  have hA : ComputableInPolyTime (fun x : NormInst => radA (toAlgInst x.toSSQ)) NormInst.enc
      (encList encFMat) := hradA.comp (toAlgInst_polyTime.comp toSSQ_polyTime)
  have hz : ComputableInPolyTime (fun q : NormInst × FMat => q.1) (encPair NormInst.enc encFMat)
      NormInst.enc := fst _ _
  have hrec : ComputableInPolyTime (fun q : NormInst × FMat =>
      recoverL ⟨q.1.field.p, q.1.field.poly⟩ q.1.n q.1.basis q.2) (encPair NormInst.enc encFMat)
      encFPair :=
    recoverL_polyTime.comp (g := fun q : NormInst × FMat =>
      (((q.1.field.p, q.1.field.poly), q.1.n, q.1.basis), q.2))
      ((((field_p_polyTime hz).prod (field_poly_polyTime hz)).prod ((n_polyTime hz).prod
        (basis_polyTime hz))).prod (snd _ _))
  exact mapWithInput (f := fun (x : NormInst) A => recoverL ⟨x.field.p, x.field.poly⟩ x.n x.basis A)
    hA hrec

/-- The encoding of the parameters of the layer loop. -/
noncomputable abbrev encLPar : NormInst × List FPair ↪ List Bool :=
  encPair NormInst.enc (encList encFPair)

/-- The encoding of the states of the layer loop. -/
abbrev encLSt : List FPair × List FPair ↪ List Bool := encPair (encList encFPair) (encList encFPair)

theorem layStep_polyTime : ComputableInPolyTime
    (fun q : (NormInst × List FPair) × (List FPair × List FPair) => layStep q.1 q.2)
    (encPair encLPar encLSt) encLSt := by
  have hz : ComputableInPolyTime (fun q : (NormInst × List FPair) × (List FPair × List FPair) =>
      q.1.1) (encPair encLPar encLSt) NormInst.enc := (fst _ _).fst'
  have hp := field_p_polyTime hz
  have hpoly := field_poly_polyTime hz
  have hn := n_polyTime hz
  have hprods := prodsP_polyTime.comp
    (g := fun q : (NormInst × List FPair) × (List FPair × List FPair) =>
      (((q.1.1.field.p, q.1.1.field.poly), q.1.1.n), q.2.1, q.1.2))
    (((hp.prod hpoly).prod hn).prod ((snd _ _).fst'.prod (fst _ _).snd'))
  have hbasis := basisP_polyTime.comp
    (g := fun q : (NormInst × List FPair) × (List FPair × List FPair) =>
      ((q.1.1.field.p, q.1.1.field.poly), q.1.1.n,
        prodsP ⟨q.1.1.field.p, q.1.1.field.poly⟩ q.1.1.n q.2.1 q.1.2))
    ((hp.prod hpoly).prod (hn.prod hprods))
  exact hbasis.prod (listAppend' (snd _ _).snd' (snd _ _).fst')

theorem basisP_shape (F : FieldPres) (n : ℕ) (ws : List FPair) :
    (∀ w ∈ basisP F n ws, ∃ v, w = normPairL F n v) ∧ (basisP F n ws).length ≤ n * n + n * n := by
  refine ⟨fun w hw => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨_, rfl⟩
  · simp only [basisP, List.length_map]
    exact List.length_take_le _ _

/-- The invariant of the layer loop used for its running time. -/
def LayShape (x : NormInst) (k : ℕ) (st : List FPair × List FPair) : Prop :=
  (∀ w ∈ st.1, ∃ v, w = normPairL x.field x.n v) ∧ st.1.length ≤ x.n * x.n + x.n * x.n ∧
    (∀ w ∈ st.2, ∃ v, w = normPairL x.field x.n v) ∧ st.2.length ≤ k * (x.n * x.n + x.n * x.n)

theorem length_encList_shape (x : NormInst) {l : List FPair}
    (h : ∀ w ∈ l, ∃ v, w = normPairL x.field x.n v) :
    (encList encFPair l).length ≤ l.length * (2 * (3 * matB x + 1) + 1) :=
  length_encList_le encFPair l fun g hg => by
    obtain ⟨v, rfl⟩ := h g hg
    exact length_encFPair_normPairL x v

theorem layRun_polyTime {radA : AlgInst → List FMat}
    (hradA : ComputableInPolyTime radA AlgInst.enc AlgInst.encMats) :
    ComputableInPolyTime (layRun radA) NormInst.enc encLSt := by
  have hR := radL_polyTime hradA
  have hpar : ComputableInPolyTime (fun x : NormInst => (x, radL radA x)) NormInst.enc encLPar :=
    ComputableInPolyTime.id'.prod hR
  have hid : ComputableInPolyTime (fun x : NormInst => x) NormInst.enc NormInst.enc :=
    ComputableInPolyTime.id'
  have hbudget : ComputableInPolyTime (fun x : NormInst => 2 * x.n * x.n) NormInst.enc encUnary :=
    unary_mul' (unary_mul' (const 2) (n_polyTime hid)) (n_polyTime hid)
  have hinit : ComputableInPolyTime
      (fun x : NormInst => (basisP x.field x.n (radL radA x), ([] : List FPair))) NormInst.enc
      encLSt := by
    have h := basisP_polyTime.comp (g := fun x : NormInst =>
      ((x.field.p, x.field.poly), x.n, radL radA x))
      (((field_p_polyTime hid).prod (field_poly_polyTime hid)).prod ((n_polyTime hid).prod hR))
    exact h.prod (const [])
  have hn : PolyBounded (fun x : NormInst => (NormInst.enc x).length) (fun x => x.n) :=
    PolyBounded.self.mono le_length_enc_n
  have hp : PolyBounded (fun x : NormInst => (NormInst.enc x).length) (fun x => x.field.p) :=
    PolyBounded.self.mono le_length_enc_p
  have hd : PolyBounded (fun x : NormInst => (NormInst.enc x).length)
      (fun x => x.field.poly.length - 1) :=
    PolyBounded.self.mono fun x => (Nat.sub_le _ _).trans (le_length_enc_poly x)
  have hm : PolyBounded (fun x : NormInst => (NormInst.enc x).length) matB := by
    unfold matB
    exact hn.mul (((PolyBounded.const 2).mul (hn.mul (((PolyBounded.const 2).mul
      (hd.mul (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1))
  have hD : PolyBounded (fun x : NormInst => (NormInst.enc x).length)
      (fun x => x.n * x.n + x.n * x.n) := (hn.mul hn).add (hn.mul hn)
  have hc : PolyBounded (fun x : NormInst => (NormInst.enc x).length)
      (fun x => 2 * (3 * matB x + 1) + 1) :=
    ((PolyBounded.const 2).mul (((PolyBounded.const 3).mul hm).add (PolyBounded.const 1))).add
      (PolyBounded.const 1)
  have hsize : PolyBounded (fun x : NormInst => (NormInst.enc x).length) (fun x =>
      2 * ((x.n * x.n + x.n * x.n) * (2 * (3 * matB x + 1) + 1)) +
        (2 * x.n * x.n) * (x.n * x.n + x.n * x.n) * (2 * (3 * matB x + 1) + 1) + 1) :=
    (((PolyBounded.const 2).mul (hD.mul hc)).add (((((PolyBounded.const 2).mul hn).mul hn).mul
      hD).mul hc)).add (PolyBounded.const 1)
  have hloop := GroupIso.loopFuelWith_spec (encPar := encLPar) (encState := encLSt)
    (par := fun x : NormInst => (x, radL radA x)) (budget := fun x => 2 * x.n * x.n)
    (init := fun x => (basisP x.field x.n (radL radA x), ([] : List FPair)))
    (done := fun _ _ => false) (step := layStep)
    hpar hbudget hinit (const false) layStep_polyTime
    (fun _ => False) LayShape (fun _ _ => 0)
    (fun x => ⟨(basisP_shape _ _ _).1, (basisP_shape _ _ _).2, by simp, by simp⟩)
    (fun x k st _ hs _ => by
      obtain ⟨h1, h2, h3, h4⟩ := hs
      refine ⟨(basisP_shape _ _ _).1, (basisP_shape _ _ _).2, fun w hw => ?_, ?_⟩
      · simp only [layStep, List.mem_append] at hw
        rcases hw with hw | hw
        · exact h3 w hw
        · exact h1 w hw
      · simp only [layStep, List.length_append]
        rw [Nat.succ_mul]
        omega)
    (fun _ h => h.elim) (fun _ _ _ h => h.elim) hsize
    (fun x k st hk hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hs
      have e1 := length_encList_shape x h1
      have e2 := length_encList_shape x h3
      have e1' : st.1.length * (2 * (3 * matB x + 1) + 1) ≤
          (x.n * x.n + x.n * x.n) * (2 * (3 * matB x + 1) + 1) := Nat.mul_le_mul_right _ h2
      have e2' : st.2.length * (2 * (3 * matB x + 1) + 1) ≤
          (2 * x.n * x.n) * (x.n * x.n + x.n * x.n) * (2 * (3 * matB x + 1) + 1) :=
        Nat.mul_le_mul_right _ (h4.trans (Nat.mul_le_mul_right _ hk))
      simp only [encLSt, length_encPair]
      omega)
  exact hloop.1

/-! ### The whole algorithm -/

theorem invPairL_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × ℕ) × FPair => invPairL ⟨z.1.1.1, z.1.1.2⟩ z.1.2 z.2)
    (encPair (encPair FqLA.encField encUnary) encFPair) encFPair := by
  unfold invPairL
  fun_prop

theorem oneP_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × ℕ => oneP ⟨z.1.1, z.1.2⟩ z.2)
    (encPair FqLA.encField encUnary) encFPair := by
  unfold oneP
  fun_prop

theorem kerStart_polyTime : ComputableInPolyTime
    (fun z : ((ℕ × List ℕ) × ℕ) × FPair => kerStart ⟨z.1.1.1, z.1.1.2⟩ z.1.2 z.2)
    (encPair (encPair FqLA.encField encUnary) encFPair) encFPair := by
  unfold kerStart linPair oneP starPairL
  dsimp only
  fun_prop

theorem oddNormAlg_polyTime {ssqA : NormInst → SSQOut} {radA : AlgInst → List FMat}
    (hssq : ComputableInPolyTime ssqA NormInst.enc SSQInst.encOut)
    (hradA : ComputableInPolyTime radA AlgInst.enc AlgInst.encMats) :
    ComputableInPolyTime (oddNormAlg ssqA radA) NormInst.enc SSQInst.encOut := by
  have hid : ComputableInPolyTime (fun x : NormInst => x) NormInst.enc NormInst.enc :=
    ComputableInPolyTime.id'
  have hfn : ComputableInPolyTime (fun x : NormInst => ((x.field.p, x.field.poly), x.n))
      NormInst.enc (encPair FqLA.encField encUnary) :=
    ((field_p_polyTime hid).prod (field_poly_polyTime hid)).prod (n_polyTime hid)
  have hT : ComputableInPolyTime (fun x : NormInst => 2 * x.n * x.n) NormInst.enc encUnary :=
    unary_mul' (unary_mul' (const 2) (n_polyTime hid)) (n_polyTime hid)
  have hone := oneP_polyTime.comp hfn
  have hinv := invPairL_polyTime.comp (g := fun x : NormInst =>
    (((x.field.p, x.field.poly), x.n), x.h)) (hfn.prod (h_polyTime hid))
  -- the parameters of the two kinds of Newton runs
  have hparI : ComputableInPolyTime (fun x : NormInst => (((x.field.p, x.field.poly), x.n,
      invPairL ⟨x.field.p, x.field.poly⟩ x.n x.h, x.h) : NPar)) NormInst.enc encNPar :=
    ((field_p_polyTime hid).prod (field_poly_polyTime hid)).prod ((n_polyTime hid).prod
      (hinv.prod (h_polyTime hid)))
  have hparO : ComputableInPolyTime (fun x : NormInst => (((x.field.p, x.field.poly), x.n,
      oneP ⟨x.field.p, x.field.poly⟩ x.n, oneP ⟨x.field.p, x.field.poly⟩ x.n) : NPar))
      NormInst.enc encNPar :=
    ((field_p_polyTime hid).prod (field_poly_polyTime hid)).prod ((n_polyTime hid).prod
      (hone.prod hone))
  have hsol : ComputableInPolyTime (fun x : NormInst => (ssqA x).1.map fun w =>
      newtonRunT ((((x.field.p, x.field.poly), x.n, invPairL ⟨x.field.p, x.field.poly⟩ x.n x.h,
        x.h) : NPar), w, 2 * x.n * x.n)) NormInst.enc (encOption encFPair) :=
    optionMapWithInput ((fst _ _).comp hssq) (newtonRunT_polyTime.comp
      (g := fun q : NormInst × FPair => ((((q.1.field.p, q.1.field.poly), q.1.n,
        invPairL ⟨q.1.field.p, q.1.field.poly⟩ q.1.n q.1.h, q.1.h) : NPar), q.2,
          2 * q.1.n * q.1.n))
      ((hparI.comp (fst _ _)).prod ((snd _ _).prod (hT.comp (fst _ _)))))
  have hg1 : ComputableInPolyTime (fun x : NormInst => (ssqA x).2.map fun g =>
      newtonRunT ((((x.field.p, x.field.poly), x.n, oneP ⟨x.field.p, x.field.poly⟩ x.n,
        oneP ⟨x.field.p, x.field.poly⟩ x.n) : NPar), g, 2 * x.n * x.n)) NormInst.enc
      (encList encFPair) :=
    mapWithInput ((snd _ _).comp hssq) (newtonRunT_polyTime.comp
      (g := fun q : NormInst × FPair => ((((q.1.field.p, q.1.field.poly), q.1.n,
        oneP ⟨q.1.field.p, q.1.field.poly⟩ q.1.n, oneP ⟨q.1.field.p, q.1.field.poly⟩ q.1.n) :
          NPar), q.2, 2 * q.1.n * q.1.n))
      ((hparO.comp (fst _ _)).prod ((snd _ _).prod (hT.comp (fst _ _)))))
  have hks : ComputableInPolyTime (fun q : NormInst × FPair =>
      kerStart ⟨q.1.field.p, q.1.field.poly⟩ q.1.n q.2) (encPair NormInst.enc encFPair) encFPair :=
    kerStart_polyTime.comp (g := fun q : NormInst × FPair =>
      (((q.1.field.p, q.1.field.poly), q.1.n), q.2)) ((hfn.comp (fst _ _)).prod (snd _ _))
  have hg2 : ComputableInPolyTime (fun x : NormInst => (layRun radA x).2.map fun b =>
      newtonRunT ((((x.field.p, x.field.poly), x.n, oneP ⟨x.field.p, x.field.poly⟩ x.n,
        oneP ⟨x.field.p, x.field.poly⟩ x.n) : NPar), kerStart ⟨x.field.p, x.field.poly⟩ x.n b,
          2 * x.n * x.n)) NormInst.enc (encList encFPair) :=
    mapWithInput ((snd _ _).comp (layRun_polyTime hradA)) (newtonRunT_polyTime.comp
      (g := fun q : NormInst × FPair => ((((q.1.field.p, q.1.field.poly), q.1.n,
        oneP ⟨q.1.field.p, q.1.field.poly⟩ q.1.n, oneP ⟨q.1.field.p, q.1.field.poly⟩ q.1.n) :
          NPar), kerStart ⟨q.1.field.p, q.1.field.poly⟩ q.1.n q.2, 2 * q.1.n * q.1.n))
      ((hparO.comp (fst _ _)).prod (hks.prod (hT.comp (fst _ _)))))
  exact hsol.prod (listAppend' hg1 hg2)

end GroupIso.W7ClOdd
