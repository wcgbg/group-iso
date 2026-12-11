import GroupIso.GroupIsoSec.ModuleTransport.SocleTheory
import GroupIso.Algo.Budget

/-!
# `group:module-transport`: the recursion on the socle

`group:module-transport`. The algorithm inducts on `a = dim M`. At each level it computes
the socles `U ≤ M`, `U' ≤ M'` with adapted bases (`group:finding-the-socle`):

* if their dimensions differ, there is no compatible pair (`spec_none_of_ne`);
* if `U = M`, the modules are sums of simple modules and are matched directly (`group:matching-sums-simple-modules`);
* otherwise it recurses once on `V = M/U`, `V' = M'/U'` (`group:matching-socle-its-quotient`) and lifts the answer
  through the semisimple comparison on `U, U'` and `group:h1-transport` (`group:module-transport`).

`ModOps` packages the three operations of one level: the socle data, the semisimple comparison,
and the lifting step. `ModOps.alg` runs the recursion with `linRecFuel` (one recursive call per
level, at most `a` levels; `group:lifting-the-triples`), and `ModOps.alg_polyTime`, `ModOps.alg_spec` prove that
it is polynomial-time and computes the complete coset of compatible pairs, assuming `ModOps.Spec`.
The output of the lifting step must be succinct: polynomial in the size of the instance alone
(`group:lifting-the-triples`, "Keep succinct generators on this domain").
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Turing.MultiTapeTM GroupIso.CayleyTable

/-- The encoding of the input of the lifting step: the instance, its socle data, and the answer
for the quotient instance. -/
noncomputable abbrev encLayerIn :
    (ModuleCompatInst × (SocleOut × SocleOut)) × ModuleCompatInst.Out ↪ List Bool :=
  encPair (encPair ModuleCompatInst.enc SocleOut.encPair') ModuleCompatInst.encOut

/-- The operations of one level of the recursion. -/
structure ModOps where
  /-- The socle data of both modules (`group:finding-the-socle`). -/
  soc : ModuleCompatInst → SocleOut × SocleOut
  /-- The comparison of sums of simple modules (`group:matching-sums-simple-modules`). -/
  semi : ModuleCompatInst → ModuleCompatInst.Out
  /-- The lifting step: from the answer for the quotient instance to the answer for the instance
  (`group:module-transport`). -/
  layer : (ModuleCompatInst × (SocleOut × SocleOut)) × ModuleCompatInst.Out →
    ModuleCompatInst.Out

/-- The specification of the operations of one level. -/
structure ModOps.Spec (O : ModOps) : Prop where
  soc_poly : ComputableInPolyTime O.soc ModuleCompatInst.enc SocleOut.encPair'
  semi_poly : ComputableInPolyTime O.semi ModuleCompatInst.enc ModuleCompatInst.encOut
  layer_poly : ComputableInPolyTime O.layer encLayerIn ModuleCompatInst.encOut
  /-- The lifted coset is succinct: polynomial in the size of the instance alone. -/
  layer_size : ∃ c k, ∀ x, (ModuleCompatInst.encOut (O.layer x)).length ≤
    c * ((ModuleCompatInst.enc x.1.1).length + 1) ^ k
  soc_spec : ∀ I, I.Valid → InstSocleSpec I (O.soc I)
  semi_spec : ∀ I, I.Valid → Semisimple I → I.Spec (O.semi I)
  layer_spec : ∀ I d r, I.Valid → InstSocleSpec I d → d.1.s = d.2.s → 0 < d.1.s → d.1.s < I.a →
    (quotInst I d).Spec r → I.Spec (O.layer ((I, d), r))

namespace ModOps

variable (O : ModOps)

/-- The base case: different socle dimensions, a zero socle, or a socle filling the module. -/
def isBase (b : ModuleCompatInst) : Bool :=
  (O.soc b).1.s != (O.soc b).2.s || (O.soc b).1.s == 0 || decide (b.a ≤ (O.soc b).1.s)

/-- The answer at a base case. -/
def leaf (b : ModuleCompatInst) : ModuleCompatInst.Out :=
  if (O.soc b).1.s == (O.soc b).2.s then O.semi b else none

/-- The recursive call: the quotient instance. -/
def pre (b : ModuleCompatInst) : ModuleCompatInst := quotInst b (O.soc b)

/-- Lifting the answer of the recursive call. -/
def post (b : ModuleCompatInst) (r : ModuleCompatInst.Out) : ModuleCompatInst.Out :=
  O.layer ((b, O.soc b), r)

/-- **The algorithm of `group:module-transport`**: the recursion on the
socle, with the dimension `a` as fuel. -/
def alg (I : ModuleCompatInst) : ModuleCompatInst.Out :=
  linRecFuel none O.isBase O.leaf O.pre O.post I.a (cleanInst I)

/-! ### Invariants -/

/-- Frames are cleaned instances with the group data and budget of the input, of smaller
dimension, and valid when the input is. -/
def FrameInv (x b : ModuleCompatInst) : Prop :=
  (∃ c : ModuleCompatInst, b = cleanInst c ∧ c.base = x.base ∧ c.a ≤ x.a ∧ c.budget = x.budget) ∧
    (x.Valid → b.Valid)

/-- The size bound of the frames. -/
def frameSize (x : ModuleCompatInst) : ℕ := cleanSize x

variable {O}

theorem frameInv_size {x b : ModuleCompatInst} (h : FrameInv x b) :
    (ModuleCompatInst.enc b).length ≤ frameSize x := by
  obtain ⟨⟨c, rfl, hb, ha, hB⟩, -⟩ := h
  exact (length_cleanInst_le c).trans (cleanSize_mono hb ha hB)

theorem frameSize_polyBounded :
    PolyBounded (fun x : ModuleCompatInst => (ModuleCompatInst.enc x).length) frameSize := by
  have hB := PolyBounded.mono (PolyBounded.self (size := fun x : ModuleCompatInst =>
    (ModuleCompatInst.enc x).length)) fun x => (le_length_mc_enc x).1
  have ha := PolyBounded.mono (PolyBounded.self (size := fun x : ModuleCompatInst =>
    (ModuleCompatInst.enc x).length)) fun x => (le_length_mc_enc x).2.1
  have hbud := PolyBounded.mono (PolyBounded.self (size := fun x : ModuleCompatInst =>
    (ModuleCompatInst.enc x).length)) fun x => (le_length_mc_enc x).2.2.1
  have hp := PolyBounded.mono (PolyBounded.self (size := fun x : ModuleCompatInst =>
    (ModuleCompatInst.enc x).length)) fun x => (le_length_mc_enc x).2.2.2.1
  have hq := PolyBounded.mono (PolyBounded.self (size := fun x : ModuleCompatInst =>
    (ModuleCompatInst.enc x).length)) fun x => (le_length_mc_enc x).2.2.2.2
  have hM : PolyBounded (fun x : ModuleCompatInst => (ModuleCompatInst.enc x).length)
      (fun x => cleanMatSize x.base.p x.a) := by
    unfold cleanMatSize
    exact ha.mul (((PolyBounded.const 2).mul (ha.mul (((PolyBounded.const 2).mul
      (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1))).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1))
  have hL : PolyBounded (fun x : ModuleCompatInst => (ModuleCompatInst.enc x).length)
      (fun x => x.base.qgens.length * (2 * cleanMatSize x.base.p x.a + 1)) :=
    hq.mul (((PolyBounded.const 2).mul hM).add (PolyBounded.const 1))
  unfold frameSize cleanSize
  exact (((PolyBounded.const 2).mul hB).add (PolyBounded.const 1)).add
    (((((PolyBounded.const 2).mul ha).add (PolyBounded.const 1)).add
      ((((PolyBounded.const 2).mul hL).add (PolyBounded.const 1)).add
        ((((PolyBounded.const 2).mul hL).add (PolyBounded.const 1)).add hbud))))

theorem isBase_false {b : ModuleCompatInst} (h : O.isBase b = false) :
    (O.soc b).1.s = (O.soc b).2.s ∧ 0 < (O.soc b).1.s ∧ (O.soc b).1.s < b.a := by
  unfold isBase at h
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not, not_le] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, Nat.pos_of_ne_zero (by simpa using h2), h3⟩

/-! ### Polynomial time and correctness -/

variable (hO : O.Spec)
include hO

theorem isBase_polyTime : ComputableInPolyTime O.isBase ModuleCompatInst.enc encBool := by
  have := hO.soc_poly
  have := so_s_polyTime
  have := mc_a_polyTime
  unfold isBase
  polytime

theorem leaf_polyTime : ComputableInPolyTime O.leaf ModuleCompatInst.enc
    ModuleCompatInst.encOut := by
  have := hO.soc_poly
  have := hO.semi_poly
  have := so_s_polyTime
  unfold leaf
  polytime

theorem pre_polyTime : ComputableInPolyTime O.pre ModuleCompatInst.enc ModuleCompatInst.enc :=
  quotInst_polyTime.comp (g := fun b => (b, O.soc b)) (ComputableInPolyTime.id'.prod hO.soc_poly)

theorem post_polyTime : ComputableInPolyTime (fun p : ModuleCompatInst × ModuleCompatInst.Out =>
    O.post p.1 p.2) (encPair ModuleCompatInst.enc ModuleCompatInst.encOut)
    ModuleCompatInst.encOut :=
  hO.layer_poly.comp (g := fun p : ModuleCompatInst × ModuleCompatInst.Out =>
    ((p.1, O.soc p.1), p.2))
    (((ComputableInPolyTime.fst _ _).prod (hO.soc_poly.comp (ComputableInPolyTime.fst _ _))).prod
      (ComputableInPolyTime.snd _ _))

/-- The leaf is correct at base frames. -/
theorem leaf_spec {b : ModuleCompatInst} (hb : b.Valid) (hbase : O.isBase b = true) :
    b.Spec (O.leaf b) := by
  have hd := hO.soc_spec b hb
  unfold isBase at hbase
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at hbase
  unfold leaf
  split
  · next hs' =>
    have hs : (O.soc b).1.s = (O.soc b).2.s := by simpa using hs'
    refine hO.semi_spec b hb (semisimple_of_le hb.base.prime hd hs ?_)
    rcases hbase with (h | h0) | h
    · exact absurd hs h
    · rcases Nat.eq_zero_or_pos b.a with ha | ha
      · omega
      · exact absurd h0 (socle_s_ne_zero hb hd ha)
    · exact h
  · next hs' =>
    exact spec_none_of_ne hb hd (by simpa using hs')

/-- The lifting step is correct at frames that are not base frames. -/
theorem post_spec {b : ModuleCompatInst} {r : ModuleCompatInst.Out} (hbase : O.isBase b = false)
    (hr : (O.pre b).Valid → (O.pre b).Spec r) : b.Valid → b.Spec (O.post b r) := by
  intro hb
  obtain ⟨hs, h0, hlt⟩ := isBase_false hbase
  have hd := hO.soc_spec b hb
  have hq : (quotInst b (O.soc b)).Spec r := hr (quotInst_valid hb hd hs)
  exact hO.layer_spec b (O.soc b) r hb hd hs h0 hlt hq

theorem alg_polyTime_and_spec :
    ComputableInPolyTime O.alg ModuleCompatInst.enc ModuleCompatInst.encOut ∧
      ∀ I : ModuleCompatInst, I.Valid → I.Spec (O.alg I) := by
  obtain ⟨cS, dS, hS⟩ := hO.semi_poly.polyBounded_length.exists_le
  obtain ⟨cL, dL, hL⟩ := hO.layer_size
  let R : ModuleCompatInst → ℕ := fun x =>
    cS * (frameSize x + 1) ^ dS + cL * (frameSize x + 1) ^ dL
  have mono : ∀ (c d u v : ℕ), u ≤ v → c * (u + 1) ^ d ≤ c * (v + 1) ^ d := fun c d u v h =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  have hR : PolyBounded (fun x : ModuleCompatInst => (ModuleCompatInst.enc x).length) R :=
    ((PolyBounded.const cS).mul ((frameSize_polyBounded.add (PolyBounded.const 1)).pow dS)).add
      ((PolyBounded.const cL).mul ((frameSize_polyBounded.add (PolyBounded.const 1)).pow dL))
  have h := linRecFuel_spec (encIn := ModuleCompatInst.enc) (encFrame := ModuleCompatInst.enc)
    (encRes := ModuleCompatInst.encOut) (fuel := fun x : ModuleCompatInst => x.a)
    (init := cleanInst) none (base := O.isBase) (leaf := O.leaf) (pre := O.pre) (post := O.post)
    mc_a_polyTime cleanInst_polyTime (isBase_polyTime hO) (leaf_polyTime hO) (pre_polyTime hO)
    (post_polyTime hO) (fun x => x.Valid) FrameInv (fun _ b => b.a)
    (fun x b r => (b.Valid → b.Spec r) ∧ (ModuleCompatInst.encOut r).length ≤ R x)
    (fun x => ⟨⟨x, rfl, rfl, le_rfl, rfl⟩, fun hx => (cleanInst_eq_of_valid hx).symm ▸ hx⟩)
    (fun x b ⟨⟨c, hbc, hb, ha, hB⟩, hv⟩ hbase => by
      obtain ⟨hs, -, -⟩ := isBase_false hbase
      refine ⟨⟨withData b (b.a - (O.soc b).1.s) (O.soc b).1.θV (O.soc b).2.θV, rfl,
        by rw [withData, hbc]; exact hb, ?_, by rw [withData, hbc]; exact hB⟩,
        fun hx => quotInst_valid (hv hx) (hO.soc_spec b (hv hx)) hs⟩
      have : b.a = c.a := by rw [hbc]; rfl
      simp only [withData]
      omega)
    (fun x hx => by simp [cleanInst])
    (fun x b _ _ hbase => by
      obtain ⟨-, h0, hlt⟩ := isBase_false hbase
      show b.a - (O.soc b).1.s < b.a
      omega)
    (fun x b hfr hbase => ⟨fun hb => leaf_spec hO hb hbase, by
      have hsz := frameInv_size hfr
      unfold leaf
      split
      · exact ((hS b).trans (mono cS dS _ _ hsz)).trans (Nat.le_add_right _ _)
      · simp⟩)
    (fun x b r hfr hbase hr => ⟨post_spec hO hbase hr.1, by
      have hsz := frameInv_size hfr
      have h1 : (ModuleCompatInst.encOut (O.post b r)).length ≤
          cL * ((ModuleCompatInst.enc b).length + 1) ^ dL := hL ((b, O.soc b), r)
      have h2 := mono cL dL _ _ hsz
      show _ ≤ cS * (frameSize x + 1) ^ dS + cL * (frameSize x + 1) ^ dL
      omega⟩)
    (size := fun x => frameSize x + R x) (frameSize_polyBounded.add hR)
    (fun x b hfr => (frameInv_size hfr).trans (Nat.le_add_right _ _))
    (fun x b r _ hr => hr.2.trans (Nat.le_add_left _ _))
  refine ⟨h.1, fun I hI => ?_⟩
  have e := cleanInst_eq_of_valid hI
  have h2 := (h.2 I hI).1 (e.symm ▸ hI)
  unfold alg
  generalize linRecFuel none O.isBase O.leaf O.pre O.post I.a (cleanInst I) = r at h2 ⊢
  rw [e] at h2
  exact h2

/-- **Polynomial time of the recursion.** -/
theorem alg_polyTime : ComputableInPolyTime O.alg ModuleCompatInst.enc ModuleCompatInst.encOut :=
  (alg_polyTime_and_spec hO).1

/-- **Correctness of the recursion**: on valid instances, the complete coset of compatible
pairs. -/
theorem alg_spec (I : ModuleCompatInst) (hI : I.Valid) : I.Spec (O.alg I) :=
  (alg_polyTime_and_spec hO).2 I hI

end ModOps

end GroupIso.GroupIsoSec.ModAlg
