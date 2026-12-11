import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Quot
import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Greedy

/-!
# Adjoining a field to `𝕂`: the tensor step

The construction of the field `𝕂` of `tensor:compatible-field-quotients`:
for valid presentations `F = F_p[z]/(G)` and `F' = F_p[x]/(g)` (degrees `D`, `m`), the Kronecker
products `L(z^a) ⊗ L'(x^b)` of the regular representations span a commutative unital algebra (the
tensor product `F ⊗ F'`, `tens_valid`); `struct:algebra` gives its factors, and the first one is a
field `K₀` of size one with ring maps `φ : F → K₀`, `φ' : F' → K₀` (`tens_step`), so that `D` and
`m` divide `[K₀ : F_p]`, which is at most `lcm(D, m)` (the compositum). The list algorithm
transports the recorded roots by `φ` (`transE`) and records `φ'(x)` (`newRoot`).

* `kField_spec`: the fold over the listed fields gives a valid presentation of a field `𝕂` of
  degree dividing `lcm(1, …, n)` and, for every listed valid field of degree at most `n`, a root of
  its defining polynomial in `𝕂`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Matrix Module GroupIso.FqLA
open GroupIso.W15T23 (entL degL i0 E_eq_span_range mem_B_iff)

/-- The presentation `F_p[x]/(g)`. -/
abbrev FP (p : ℕ) (g : List ℕ) : FieldPres := ⟨p, g⟩

section Tens

variable {p : ℕ} [hp : Fact p.Prime] {G g : List ℕ}

/-- The tensor product as an instance of `struct:algebra`. -/
noncomputable abbrev tI (p : ℕ) (G g : List ℕ) (budget : ℕ) : AlgInst :=
  ⟨p, (FP p G).deg * (FP p g).deg, tensBasis (FP p G) (FP p g), budget⟩

theorem length_tensBasis (F F' : FieldPres) : (tensBasis F F').length = F.deg * F'.deg := by
  simp [tensBasis]

theorem dec_powL (F : FieldPres) (a : ℕ) :
    F.dec (powL a) = AdjoinRoot.root F.toPoly ^ a := by
  rw [powL, dec_replicate_append, GroupIso.MTC.Alg.dec_one, mul_one]

variable (hG : (FP p G).Valid) (hg : (FP p g).Valid)
include hG hg

theorem tens_dec (budget : ℕ) (i : ℕ) (hi : i < (FP p G).deg * (FP p g).deg) :
    (tI p G g budget).dec ((tensBasis (FP p G) (FP p g)).getD i []) =
      kronM (regM hG (AdjoinRoot.root (FP p G).toPoly ^ (i / (FP p g).deg)))
        (regM hg (AdjoinRoot.root (FP p g).toPoly ^ (i % (FP p g).deg))) := by
  rw [tensBasis, getD_map_range _ _ _ hi, AlgInst.dec]
  change decMat (decFp p) ((FP p G).deg * (FP p g).deg) ((FP p G).deg * (FP p g).deg)
    (kronL p (FP p G).deg (FP p g).deg _ _) = _
  rw [decMat_kronL, decMat_regL hG, decMat_regL hg, dec_powL, dec_powL]

theorem tens_mem (budget : ℕ) (x : (FP p G).K) (y : (FP p g).K) :
    kronM (regM hG x) (regM hg y) ∈ (tI p G g budget).E := by
  have hD : 0 < (FP p g).deg := hg.deg_pos
  have hbas : ∀ (a : Fin (FP p G).deg) (b : Fin (FP p g).deg),
      kronM (regM hG (AdjoinRoot.root (FP p G).toPoly ^ (a : ℕ)))
        (regM hg (AdjoinRoot.root (FP p g).toPoly ^ (b : ℕ))) ∈ (tI p G g budget).E := by
    intro a b
    have hi : (a : ℕ) * (FP p g).deg + b < (FP p G).deg * (FP p g).deg := by
      have := a.2; have := b.2; nlinarith
    have hd := tens_dec hG hg budget _ hi
    have h1 : ((a : ℕ) * (FP p g).deg + b) / (FP p g).deg = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt b.2, zero_add]
    have h2 : ((a : ℕ) * (FP p g).deg + b) % (FP p g).deg = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2]
    rw [h1, h2] at hd
    rw [← hd, E_eq_span_range]
    exact Submodule.subset_span ⟨⟨_, by rw [length_tensBasis]; exact hi⟩, rfl⟩
  have hx : x ∈ Submodule.span (ZMod p) (Set.range (powBasis hG)) := by
    rw [(powBasis hG).span_eq]; trivial
  have hy : y ∈ Submodule.span (ZMod p) (Set.range (powBasis hg)) := by
    rw [(powBasis hg).span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [powBasis_apply, powBasis_apply]
      exact hbas a b
    | zero => rw [map_zero, kronM_zero_right]; exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      rw [map_add, kronM_add_right]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [map_smul, kronM_smul_right]; exact Submodule.smul_mem _ c hy
  | zero => rw [map_zero, kronM_zero_left]; exact Submodule.zero_mem _
  | add x z _ _ hx hz =>
    rw [map_add, kronM_add_left]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx =>
    rw [map_smul, kronM_smul_left]; exact Submodule.smul_mem _ c hx

/-- The span of the Kronecker products of the regular representations. -/
def tSet (hG : (FP p G).Valid) (hg : (FP p g).Valid) :
    Set (Matrix (Fin ((FP p G).deg * (FP p g).deg)) (Fin ((FP p G).deg * (FP p g).deg)) (ZMod p)) :=
  {M | ∃ x y, M = kronM (regM hG x) (regM hg y)}

omit hG hg in
theorem regM_comm (hF : (FP p G).Valid) (x y : (FP p G).K) :
    regM hF x * regM hF y = regM hF y * regM hF x := by
  rw [← map_mul, ← map_mul, mul_comm]

theorem tens_E (budget : ℕ) :
    (tI p G g budget).E = Submodule.span (ZMod p) (tSet hG hg) := by
  apply le_antisymm
  · rw [E_eq_span_range]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨_, _, tens_dec hG hg budget i
      (lt_of_lt_of_eq i.2 (length_tensBasis _ _))⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, y, rfl⟩
    exact tens_mem hG hg budget x y

theorem tens_mul (budget : ℕ) :
    ∀ u ∈ (tI p G g budget).E, ∀ w ∈ (tI p G g budget).E,
      u * w ∈ (tI p G g budget).E ∧ u * w = w * u := by
  intro u hu w hw
  rw [tens_E hG hg] at hu hw ⊢
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, y, rfl⟩ := hu
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x', y', rfl⟩ := hw
      refine ⟨Submodule.subset_span ⟨x * x', y * y', ?_⟩, kronM_comm (regM_comm hG _ _)
        (regM_comm hg _ _)⟩
      rw [map_mul, map_mul, kronM_mul]
    | zero => exact ⟨by rw [Matrix.mul_zero]; exact Submodule.zero_mem _,
        by rw [Matrix.mul_zero, Matrix.zero_mul]⟩
    | add w z _ _ hw hz =>
      rw [Matrix.mul_add, Matrix.add_mul]
      exact ⟨Submodule.add_mem _ hw.1 hz.1, by rw [hw.2, hz.2]⟩
    | smul c w _ hw =>
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact ⟨Submodule.smul_mem _ c hw.1, by rw [hw.2]⟩
  | zero => exact ⟨by rw [Matrix.zero_mul]; exact Submodule.zero_mem _,
      by rw [Matrix.mul_zero, Matrix.zero_mul]⟩
  | add u z _ _ hu hz =>
    rw [Matrix.add_mul, Matrix.mul_add]
    exact ⟨Submodule.add_mem _ hu.1 hz.1, by rw [hu.2, hz.2]⟩
  | smul c u _ hu =>
    rw [Matrix.smul_mul, Matrix.mul_smul]
    exact ⟨Submodule.smul_mem _ c hu.1, by rw [hu.2]⟩

/-- **The tensor product is a valid instance of `struct:algebra`.** -/
theorem tens_valid {budget : ℕ} (hb : p ≤ budget) : (tI p G g budget).Valid := by
  refine ⟨hp.out, fun A hA => ?_, ?_, fun x hx y hy => (tens_mul hG hg budget x hx y hy).1, hb⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hA
    refine ⟨by simp [kronL], fun r hr => ?_⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 he
    refine ⟨rfl, fun a ha => ?_⟩
    rw [List.mem_singleton] at ha
    rw [ha, max_eq_left hp.out.one_lt.le]
    exact Nat.mod_lt _ hp.out.pos
  · have := tens_mem hG hg budget 1 1
    rwa [map_one, map_one, kronM_one] at this

end Tens

/-! ### The first factor of the tensor product -/

section Step

variable {p : ℕ} [hp : Fact p.Prime] {G g : List ℕ}

theorem length_combE (p N : ℕ) (cs : FVec) (es : List FElt) : (combE p N cs es).length = N := by
  simp [combE]

theorem velt_map_singleton (z : FElt) (a : ℕ) :
    GroupIso.GroupIsoSec.ModAlg.velt (z.map fun a => [a]) a = z.getD a 0 := by
  unfold GroupIso.GroupIsoSec.ModAlg.velt
  by_cases h : a < z.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getD_eq_getElem _ _ h]
    rfl
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by omega)]
    rfl

/-- **The tensor step** (`tensor:compatible-field-quotients`): the first factor `K₀` of the tensor product of
`F = F_p[z]/(G)` and `F' = F_p[x]/(g)` is a field of size one, of degree divisible by `D` and `m`
and at most `lcm(D, m)`, receiving ring maps `φ : F → K₀`, `φ' : F' → K₀`; the listed transports
`transE` and `newRoot` decode to `φ(z)` and `φ'(x)`. -/
theorem tens_step (hG : (FP p G).Valid) (hg : (FP p g).Valid) {budget : ℕ} (hb : p ≤ budget) :
    (tensQ (FP p G) (FP p g) budget).1.getD 0 0 = 1 ∧
      (FP p ((tensQ (FP p G) (FP p g) budget).2.1.getD 0 [])).Valid ∧
      ((tensQ (FP p G) (FP p g) budget).2.1.getD 0 []).map (fun a => a % max p 1) =
        (tensQ (FP p G) (FP p g) budget).2.1.getD 0 [] ∧
      degL (tensQ (FP p G) (FP p g) budget) 0 =
        (FP p ((tensQ (FP p G) (FP p g) budget).2.1.getD 0 [])).deg ∧
      (FP p ((tensQ (FP p G) (FP p g) budget).2.1.getD 0 [])).deg =
        Nat.lcm (FP p G).deg (FP p g).deg ∧
      ∃ (φ1 : (FP p G).K →+* (FP p ((tensQ (FP p G) (FP p g) budget).2.1.getD 0 [])).K)
        (φ2 : (FP p g).K →+* (FP p ((tensQ (FP p G) (FP p g) budget).2.1.getD 0 [])).K),
        (∀ z : FElt, z.length ≤ (FP p G).deg →
          (FP p ((tensQ (FP p G) (FP p g) budget).2.1.getD 0 [])).dec
            (transE (FP p G) (FP p g) (tensQ (FP p G) (FP p g) budget) z) = φ1 ((FP p G).dec z)) ∧
        (FP p ((tensQ (FP p G) (FP p g) budget).2.1.getD 0 [])).dec
            (newRoot (FP p G) (FP p g) (tensQ (FP p G) (FP p g) budget)) =
          φ2 (AdjoinRoot.root (FP p g).toPoly) := by
  set I := tI p G g budget with hI
  set q := tensQ (FP p G) (FP p g) budget with hq
  have hvalid : I.Valid := tens_valid hG hg hb
  have hQ : I.QuotSpec q := (Classical.choose_spec GroupIso.Cited.ron90_quotient).2 _ hvalid
  have hDm : 0 < I.m := Nat.mul_pos hG.deg_pos hg.deg_pos
  obtain ⟨ht, ha0⟩ := first_factor hQ hvalid.2.2.1 hDm
    (fun x hx y hy => (tens_mul hG hg budget x hx y hy).2)
  set j0 : Fin q.t := ⟨0, ht⟩
  obtain ⟨-, -, hval, hlen2, hwf, -⟩ := id hQ
  have hF0 : (FP p (q.2.1.getD 0 [])).Valid := hval j0
  -- the field structures
  have : Fact (Irreducible (FP p G).toPoly) := ⟨hG.irreducible⟩
  have : Fact (Irreducible (FP p g).toPoly) := ⟨hg.irreducible⟩
  have : Fact (Irreducible (FP p (q.2.1.getD 0 [])).toPoly) := ⟨hF0.irreducible⟩
  have hpG : Fact (FP p G).p.Prime := hp
  have hpg : Fact (FP p g).p.Prime := hp
  have hp0 : Fact (FP p (q.2.1.getD 0 [])).p.Prime := hp
  -- the algebra as a subalgebra
  obtain ⟨Bt, hBt⟩ : ∃ Bt : Subalgebra (ZMod p) (Matrix (Fin I.m) (Fin I.m) (ZMod p)),
      Subalgebra.toSubmodule Bt = I.E :=
    ⟨I.E.toSubalgebra hvalid.2.2.1 fun x y hx hy => (tens_mul hG hg budget x hx y hy).1,
      Submodule.toSubalgebra_toSubmodule _ _ _⟩
  obtain ⟨f00, hf00, hsurj0, -⟩ := exists_facH hBt hQ j0 ha0
  let f0 : Bt →+* (FP p (q.2.1.getD 0 [])).K := f00
  have hf0 := hf00
  have hsurj : Function.Surjective f0 := hsurj0
  -- the two inclusions
  let ι1 : (FP p G).K →+* Bt :=
    { toFun := fun x => ⟨kronM (regM hG x) 1, (mem_B_iff hBt _).2 (by
        have := tens_mem hG hg budget x 1; rwa [map_one] at this)⟩
      map_one' := Subtype.ext (by simp [kronM_one])
      map_mul' := fun x y => Subtype.ext (by
        show kronM (regM hG (x * y)) 1 = kronM (regM hG x) 1 * kronM (regM hG y) 1
        rw [map_mul, ← kronM_mul, Matrix.mul_one])
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by
        show kronM (regM hG (x + y)) 1 = kronM (regM hG x) 1 + kronM (regM hG y) 1
        rw [map_add, kronM_add_left]) }
  let ι2 : (FP p g).K →+* Bt :=
    { toFun := fun y => ⟨kronM 1 (regM hg y), (mem_B_iff hBt _).2 (by
        have := tens_mem hG hg budget 1 y; rwa [map_one] at this)⟩
      map_one' := Subtype.ext (by simp [kronM_one])
      map_mul' := fun x y => Subtype.ext (by
        show kronM 1 (regM hg (x * y)) = kronM 1 (regM hg x) * kronM 1 (regM hg y)
        rw [map_mul, ← kronM_mul, Matrix.mul_one])
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by
        show kronM 1 (regM hg (x + y)) = kronM 1 (regM hg x) + kronM 1 (regM hg y)
        rw [map_add, kronM_add_right]) }
  let φ1 := f0.comp ι1
  let φ2 := f0.comp ι2
  -- the values at the powers of the generators
  have hentry : ∀ i (hi : i < I.basis.length) (x : Bt),
      (x : Matrix (Fin I.m) (Fin I.m) (ZMod p)) = I.dec (I.basis.getD i []) →
      f0 x = (FP p (q.2.1.getD 0 [])).dec (entL q i 0) := fun i hi x hx =>
    facH_basis hf0 ⟨i, hi⟩ x hx
  have hlenB : I.basis.length = (FP p G).deg * (FP p g).deg := length_tensBasis _ _
  have hφ1 : ∀ a < (FP p G).deg, φ1 (AdjoinRoot.root (FP p G).toPoly ^ a) =
      (FP p (q.2.1.getD 0 [])).dec (entL q (a * (FP p g).deg) 0) := by
    intro a ha
    have hi : a * (FP p g).deg < (FP p G).deg * (FP p g).deg :=
      Nat.mul_lt_mul_of_pos_right ha hg.deg_pos
    refine hentry _ (by rw [hlenB]; exact hi) _ ?_
    rw [tens_dec hG hg budget _ hi, Nat.mul_div_cancel _ hg.deg_pos, Nat.mul_mod_left, pow_zero,
      map_one]
    rfl
  have hφ2 : ∀ b < (FP p g).deg, φ2 (AdjoinRoot.root (FP p g).toPoly ^ b) =
      (FP p (q.2.1.getD 0 [])).dec (entL q b 0) := by
    intro b hb'
    have hi : b < (FP p G).deg * (FP p g).deg :=
      lt_of_lt_of_le hb' (Nat.le_mul_of_pos_left _ hG.deg_pos)
    refine hentry _ (by rw [hlenB]; exact hi) _ ?_
    rw [tens_dec hG hg budget _ hi, Nat.div_eq_of_lt hb', Nat.mod_eq_of_lt hb', pow_zero, map_one]
    rfl
  -- the lengths of the listed images
  have hlenE : ∀ i < I.basis.length, (entL q i 0).length ≤ (FP p (q.2.1.getD 0 [])).deg := by
    intro i hi
    have hw := hwf i (by rw [hlen2]; exact hi) j0
    have hrow : ((q.2.2.getD i []).getD 0 []).getD 0 [] ∈ (q.2.2.getD i []).getD 0 [] :=
      W15T23.getD_mem' (by rw [hw.1, ha0]; omega)
    have hr := hw.2 _ hrow
    have hent : entL q i 0 ∈ ((q.2.2.getD i []).getD 0 []).getD 0 [] :=
      W15T23.getD_mem' (by rw [hr.1, ha0]; omega)
    exact (hr.2 _ hent).1.le
  -- the degrees
  have hfin : ∀ (F : FieldPres) (hF : F.Valid) [Fact F.p.Prime], Finite F.K := fun F hF _ => by
    have : Module.Finite (ZMod F.p) F.K := Module.Finite.of_basis (powBasis hF)
    exact Module.finite_of_finite (ZMod F.p)
  have := hfin _ hG
  have := hfin _ hg
  have := hfin _ hF0
  have hdegK : ∀ (F : FieldPres) (hF : F.Valid) [Fact F.p.Prime], finrank (ZMod F.p) F.K = F.deg :=
      fun F hF _ => by
    rw [Module.finrank_eq_card_basis (powBasis hF), Fintype.card_fin]
  have hd1 : (FP p G).deg ∣ (FP p (q.2.1.getD 0 [])).deg := by
    have := finrank_dvd_of_ringHom (p := p) φ1
    rwa [hdegK _ hG, hdegK _ hF0] at this
  have hd2 : (FP p g).deg ∣ (FP p (q.2.1.getD 0 [])).deg := by
    have := finrank_dvd_of_ringHom (p := p) φ2
    rwa [hdegK _ hg, hdegK _ hF0] at this
  have hlcm : (FP p (q.2.1.getD 0 [])).deg ≤ Nat.lcm (FP p G).deg (FP p g).deg := by
    set l := Nat.lcm (FP p G).deg (FP p g).deg
    have hl : 0 < l := Nat.lcm_pos hG.deg_pos hg.deg_pos
    have hchar : CharP (FP p (q.2.1.getD 0 [])).K p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
    have hcard : ∀ (F : FieldPres) (hF : F.Valid) [Fact (Irreducible F.toPoly)] [Fact F.p.Prime]
        (x : F.K) (k : ℕ), F.deg ∣ k → x ^ (F.p ^ k) = x := by
      intro F hF _ _ x k hk
      have := hfin F hF
      have : Fintype F.K := Fintype.ofFinite _
      have hc : Fintype.card F.K = F.p ^ F.deg := by
        rw [← FiniteField.pow_finrank_eq_card F.p F.K, hdegK F hF]
      obtain ⟨r, rfl⟩ := hk
      rw [pow_mul, ← hc]
      exact FiniteField.pow_card_pow r x
    -- every element of the first factor is fixed by `y ↦ y^(p^l)`
    have key : ∀ x, x ∈ Submodule.span (ZMod p) (tSet hG hg) → ∀ hx : x ∈ Bt,
        (f0 ⟨x, hx⟩) ^ (p ^ l) = f0 ⟨x, hx⟩ := by
      intro x hx'
      induction hx' using Submodule.span_induction with
      | mem x hmem =>
        intro hx
        obtain ⟨u, v, rfl⟩ := hmem
        have e : (⟨kronM (regM hG u) (regM hg v), hx⟩ : Bt) = ι1 u * ι2 v := Subtype.ext (by
          show _ = kronM (regM hG u) 1 * kronM 1 (regM hg v)
          rw [← kronM_mul, Matrix.mul_one, Matrix.one_mul])
        rw [e, map_mul]
        show (φ1 u * φ2 v) ^ (p ^ l) = φ1 u * φ2 v
        rw [mul_pow, ← map_pow φ1, ← map_pow φ2,
          hcard (FP p G) hG u l (Nat.dvd_lcm_left _ _), hcard (FP p g) hg v l (Nat.dvd_lcm_right _ _)]
      | zero =>
        intro hx
        have e : (⟨0, hx⟩ : Bt) = 0 := rfl
        rw [e, map_zero, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
      | add x z hx1 hz1 ihx ihz =>
        intro hx
        have mx : x ∈ Bt := by
          show x ∈ Subalgebra.toSubmodule Bt
          rw [hBt, tens_E hG hg budget]; exact hx1
        have mz : z ∈ Bt := by
          show z ∈ Subalgebra.toSubmodule Bt
          rw [hBt, tens_E hG hg budget]; exact hz1
        have e : (⟨x + z, hx⟩ : Bt) = ⟨x, mx⟩ + ⟨z, mz⟩ := rfl
        rw [e, map_add, add_pow_char_pow, ihx mx, ihz mz]
      | smul c x hx1 ihx =>
        intro hx
        have mx : x ∈ Bt := by
          show x ∈ Subalgebra.toSubmodule Bt
          rw [hBt, tens_E hG hg budget]; exact hx1
        have e : (⟨c • x, hx⟩ : Bt) = c • ⟨x, mx⟩ := rfl
        rw [e, ringHom_zsmul', smul_pow, ihx mx, ZMod.pow_card_pow]
    have hfix : ∀ y : (FP p (q.2.1.getD 0 [])).K, y ^ (p ^ l) = y := by
      intro y
      obtain ⟨⟨x, hx⟩, rfl⟩ := hsurj y
      have hx' : x ∈ Submodule.span (ZMod p) (tSet hG hg) := by
        rw [← tens_E hG hg budget, ← hBt]; exact hx
      exact key x hx' hx
    have := finrank_le_of_pow (p := p) hl hfix
    rwa [hdegK _ hF0] at this
  have hdegeq : (FP p (q.2.1.getD 0 [])).deg = Nat.lcm (FP p G).deg (FP p g).deg :=
    le_antisymm hlcm (Nat.le_of_dvd hF0.deg_pos (Nat.lcm_dvd hd1 hd2))
  have hmap : (q.2.1.getD 0 []).map (fun a => a % max p 1) = q.2.1.getD 0 [] := by
    conv_rhs => rw [← List.map_id (q.2.1.getD 0 [])]
    refine List.map_congr_left fun a ha => ?_
    rw [max_eq_left hp.out.one_lt.le]
    exact Nat.mod_eq_of_lt (hF0.reduced a ha)
  refine ⟨ha0, hF0, hmap, rfl, hdegeq, φ1, φ2, fun z hz => ?_, ?_⟩
  · rw [transE, dec_combE hF0 _ _ _ (by
      intro a ha
      rw [List.length_map, List.length_range] at ha
      rw [getD_map_range _ _ _ ha]
      exact hlenE _ (by rw [hlenB]; exact Nat.mul_lt_mul_of_pos_right ha hg.deg_pos)),
      dec_eq_sum_range z hz, map_sum, List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [velt_map_singleton, getD_map_range _ _ _ ha, ← hφ1 a ha, map_mul, map_pow, map_natCast]
  · rw [newRoot, dec_combE hF0 _ _ _ (by
      intro b hb'
      rw [List.length_map, List.length_range] at hb'
      rw [getD_map_range _ _ _ hb']
      exact hlenE _ (by rw [hlenB]; exact lt_of_lt_of_le hb' (Nat.le_mul_of_pos_left _ hG.deg_pos)))]
    have hr : AdjoinRoot.root (FP p g).toPoly = (FP p g).dec (FqLA.red (FP p g) [0, 1]) := by
      rw [dec_red hg, dec_cons, dec_cons, dec_nil]; simp
    rw [hr, dec_eq_sum_range _ (length_red _).le, map_sum, List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun b hb' => ?_
    rw [Finset.mem_range] at hb'
    rw [velt_map_singleton, getD_map_range _ _ _ hb', ← hφ2 b hb', map_mul, map_pow, map_natCast]

end Step

/-! ### The field `𝕂` with the recorded roots -/

section KField

variable {p : ℕ} [hp : Fact p.Prime]

theorem prime_pres_valid : (FP p [0, 1]).Valid where
  prime := hp.out
  deg_pos := by simp [FieldPres.deg]
  monic := rfl
  reduced := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hp.out.pos
    · exact hp.out.one_lt
  irreducible := by
    rw [GroupIso.MTC.primePres_toPoly]
    exact Polynomial.irreducible_X

/-- The invariant of the adjunction fold, after the fields `done`. -/
def KInv (p n : ℕ) (st : List ℕ × List FElt) (done : List (List ℕ)) : Prop :=
  (FP p st.1).Valid ∧ (FP p st.1).deg ∣ Nat.lcmUpto n ∧ st.2.length = done.length ∧
    (∀ z ∈ st.2, z.length ≤ (FP p st.1).deg) ∧
    ∀ t < done.length, (FP p (done.getD t [])).Valid →
      evalR (done.getD t []) ((FP p st.1).dec (st.2.getD t [])) = 0

theorem kInv_step {n cap budget : ℕ} (hb : p ≤ budget) (hcap : Nat.lcmUpto n ≤ cap)
    {st : List ℕ × List FElt} {done : List (List ℕ)} (h : KInv p n st done) {g : List ℕ}
    (hg : ((FP p g).Valid ∧ (FP p g).deg ≤ n) ∨ (FP p g).deg = 0) :
    KInv p n (tensStep p cap budget st g) (done ++ [g]) := by
  obtain ⟨hV, hdvd, hlen, hzl, hroot⟩ := h
  rcases hg with ⟨hgv, hgn⟩ | hg0
  · obtain ⟨ha0, hF0, hmap, hdegL, hlcm, φ1, φ2, htr, hnr⟩ := tens_step hV hgv hb
    have hldvd : Nat.lcm (FP p st.1).deg (FP p g).deg ∣ Nat.lcmUpto n :=
      Nat.lcm_dvd hdvd (dvd_lcmUpto hgv.deg_pos hgn)
    have hcond : 0 < (FieldPres.deg ⟨p, g⟩) ∧ (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget).1.getD 0 0 = 1 ∧
        degL (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget) 0 ≤ cap := by
      refine ⟨hgv.deg_pos, ha0, ?_⟩
      rw [hdegL, hlcm]
      exact (Nat.le_of_dvd (Nat.lcmUpto_pos n) hldvd).trans hcap
    simp only [tensStep, hcond, and_self, ↓reduceIte, hmap]
    refine ⟨hF0, by rw [hlcm]; exact hldvd, by simp [hlen], fun z hz => ?_, fun t ht hvt => ?_⟩
    · rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
        rw [transE, length_combE, hdegL]
      · rw [List.mem_singleton] at hz
        rw [hz, newRoot, length_combE, hdegL]
    · rw [List.length_append, List.length_singleton] at ht
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · have h1 : (done ++ [g]).getD t [] = done.getD t [] := by
          rw [List.getD_append _ _ _ _ ht]
        have h2 : ((st.2.map fun z => transE ⟨p, st.1⟩ ⟨p, g⟩ (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget) z) ++
            [newRoot ⟨p, st.1⟩ ⟨p, g⟩ (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget)]).getD t [] =
            transE ⟨p, st.1⟩ ⟨p, g⟩ (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget) (st.2.getD t []) := by
          rw [List.getD_append _ _ _ _ (by rw [List.length_map, hlen]; exact ht),
            List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact ht), List.getElem_map,
            List.getD_eq_getElem _ _ (by rw [hlen]; exact ht)]
        rw [h1] at hvt ⊢
        rw [h2, htr _ (hzl _ (by
          rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact ht)]; exact List.getElem_mem _)),
          ← evalR_map, hroot t ht hvt, map_zero]
      · have h1 : (done ++ [g]).getD done.length [] = g := by
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
        have h2 : ((st.2.map fun z => transE ⟨p, st.1⟩ ⟨p, g⟩ (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget) z) ++
            [newRoot ⟨p, st.1⟩ ⟨p, g⟩ (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget)]).getD done.length [] =
            newRoot ⟨p, st.1⟩ ⟨p, g⟩ (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget) := by
          rw [List.getD_append_right _ _ _ _ (by rw [List.length_map, hlen]),
            List.length_map, hlen, Nat.sub_self]; rfl
        rw [h1, h2, hnr, ← evalR_map]
        exact (congrArg φ2 (evalR_root (FP p g))).trans (map_zero φ2)
  · have hcond : ¬ (0 < (FieldPres.deg ⟨p, g⟩) ∧ (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget).1.getD 0 0 = 1 ∧
        degL (tensQ ⟨p, st.1⟩ ⟨p, g⟩ budget) 0 ≤ cap) := fun h => by
      have := h.1; rw [hg0] at this; exact lt_irrefl 0 this
    simp only [tensStep, hcond, ↓reduceIte]
    refine ⟨hV, hdvd, by simp [hlen], fun z hz => ?_, fun t ht hvt => ?_⟩
    · rcases List.mem_append.1 hz with hz | hz
      · exact hzl z hz
      · rw [List.mem_singleton] at hz; rw [hz]; simp
    · rw [List.length_append, List.length_singleton] at ht
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · rw [List.getD_append _ _ _ _ ht] at hvt ⊢
        rw [List.getD_append _ _ _ _ (by rw [hlen]; exact ht)]
        exact hroot t ht hvt
      · exfalso
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self] at hvt
        have := hvt.deg_pos
        simp only [List.getD_cons_zero] at this
        omega

/-- **The field `𝕂`** (`tensor:compatible-field-quotients`): if every listed polynomial is a valid field of degree
at most `n` or has degree zero, and `lcm(1, …, n) ≤ cap`, the fold gives a valid presentation of a
field and, for every listed valid field, a root of its polynomial in `𝕂`. -/
theorem kField_spec {n cap budget : ℕ} (hb : p ≤ budget) (hcap : Nat.lcmUpto n ≤ cap)
    (gs : List (List ℕ)) (hgs : ∀ g ∈ gs, ((FP p g).Valid ∧ (FP p g).deg ≤ n) ∨ (FP p g).deg = 0) :
    (FP p (kField p cap budget gs).1).Valid ∧ (kField p cap budget gs).2.length = gs.length ∧
      ∀ t < gs.length, (FP p (gs.getD t [])).Valid →
        evalR (gs.getD t []) ((FP p (kField p cap budget gs).1).dec
          ((kField p cap budget gs).2.getD t [])) = 0 := by
  have key : ∀ (l : List (List ℕ)) (st : List ℕ × List FElt) (done : List (List ℕ)),
      KInv p n st done → (∀ g ∈ l, ((FP p g).Valid ∧ (FP p g).deg ≤ n) ∨ (FP p g).deg = 0) →
      KInv p n (l.foldl (tensStep p cap budget) st) (done ++ l) := by
    intro l
    induction l with
    | nil => intro st done h _; simpa using h
    | cons g l ih =>
      intro st done h hl
      rw [List.foldl_cons, show done ++ g :: l = (done ++ [g]) ++ l by simp]
      exact ih _ _ (kInv_step hb hcap h (hl g (List.mem_cons_self))) fun g' hg' =>
        hl g' (List.mem_cons_of_mem _ hg')
  have h0 : KInv p n ([0, 1], []) [] := by
    refine ⟨prime_pres_valid, ?_, rfl, fun z hz => by simp at hz, fun t ht => by simp at ht⟩
    show (FieldPres.deg ⟨p, [0, 1]⟩) ∣ _
    simp [FieldPres.deg]
  obtain ⟨hV, -, hlen, -, hroot⟩ := key gs _ [] h0 hgs
  rw [List.nil_append] at hlen hroot
  exact ⟨hV, hlen, hroot⟩

end KField

end GroupIso.W18FMaps
