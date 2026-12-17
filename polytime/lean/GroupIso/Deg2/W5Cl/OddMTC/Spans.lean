import GroupIso.Deg2.W5Cl.OddMTC.Alg

/-!
# Spans of the lists of the odd lifting algorithm

* `spanP`: the `K`-span of a list of decoded pairs.
* `basisP_span`, `prodsP_span`: `basisP` keeps the span, and the products span the product of the
  spans.
* `radL_span`: `radL` spans `J = rad F` (from `GroupIso.Cited.ron90_radical`).
* `layRun_spec`: after the loop, the collected list contains, for every `1 ≤ i ≤ 2n²`, a list
  spanning `J^i`, and all its elements lie in `J`.
-/

namespace GroupIso.W7ClOdd

open Turing.MultiTapeTM GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC
  GroupIso.FqLA Matrix

/-- The span of the decoded pairs of a list. -/
def spanP {K : Type*} [CommRing K] (dec : FElt → K) (n : ℕ) (ws : List FPair) :
    Submodule K (E n K) :=
  Submodule.span K {z | ∃ w ∈ ws, decPair dec n w = z}

theorem mem_spanP {K : Type*} [CommRing K] {dec : FElt → K} {n : ℕ} {ws : List FPair} {w : FPair}
    (hw : w ∈ ws) : decPair dec n w ∈ spanP dec n ws :=
  Submodule.subset_span ⟨w, hw, rfl⟩

variable {F : FieldPres} (hF : F.Valid)

include hF in
theorem decPair_normPairL' (n : ℕ) (w : FPair) :
    decPair F.dec n (normPairL F n w) = decPair F.dec n w := by
  simp only [normPairL, decPair, decMat_normMat hF]

theorem spanP_map_eq {K : Type*} [CommRing K] (dec : FElt → K) (n : ℕ) (vs : List FVec)
    (f : FVec → FPair) (hf : ∀ v, decPair dec n (f v) = toE (decVec dec (n * n + n * n) v)) :
    spanP dec n (vs.map f) =
      (spanVecs dec (n * n + n * n) vs).map (toELin : _ ≃ₗ[K] E n K).toLinearMap := by
  rw [spanP, spanVecs, Submodule.map_span]
  congr 1
  ext z
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, (hf v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨f v, ⟨v, hv, rfl⟩, hf v⟩

theorem spanP_eq_map {K : Type*} [CommRing K] (dec : FElt → K) (n : ℕ) (ws : List FPair) :
    (spanVecs dec (n * n + n * n) (ws.map (pairToVec n))).map
      (toELin : _ ≃ₗ[K] E n K).toLinearMap = spanP dec n ws := by
  rw [spanP, spanVecs, Submodule.map_span]
  congr 1
  ext z
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
    exact ⟨w, hw, by rw [decVec_pairToVec]; exact (toE_ofE _).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, by
      show toE _ = _; rw [decVec_pairToVec]; exact toE_ofE _⟩

include hF in
theorem basisP_span (n : ℕ) (ws : List FPair) :
    spanP F.dec n (basisP F n ws) = spanP F.dec n ws := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  set D := n * n + n * n
  set SB := spanBasis F D (ws.map (pairToVec n))
  have hli := spanBasis_linearIndependent hF D (ws.map (pairToVec n))
  have hlen : SB.length ≤ D := by
    have := hli.fintype_card_le_finrank
    simpa [D] using this
  have h1 : basisP F n ws = SB.map fun v => normPairL F n (vecToPair n v) := by
    rw [basisP, List.take_of_length_le hlen]
  rw [h1, spanP_map_eq _ n SB _ fun v => by rw [decPair_normPairL' hF, decPair_vecToPair],
    spanBasis_span hF, spanP_eq_map]

include hF in
theorem prodsP_span (n : ℕ) (ws rs : List FPair) :
    spanP F.dec n (prodsP F n ws rs) = spanP F.dec n ws * spanP F.dec n rs := by
  rw [spanP, spanP, spanP, Submodule.span_mul_span]
  congr 1
  ext z
  simp only [prodsP, List.mem_flatMap, List.mem_map, Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨w, hw, r, hr, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, _, ⟨r, hr, rfl⟩, (decPair_mulPairL hF n w r).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, _, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, hw, r, hr, rfl⟩, decPair_mulPairL hF n w r⟩

/-! ### The radical -/

section Rad

variable {x : NormInst} (hFx : x.field.Valid)
  (hv : x.toSSQ.ValidOver x.field.dec x.field.p x.field.deg)

include hFx hv in
/-- **`radL` spans `J`.** -/
theorem radL_span {radA : AlgInst → List FMat}
    (hrad : (toAlgInst x.toSSQ).RadSpec (radA (toAlgInst x.toSSQ))) :
    spanP x.field.dec x.n (radL radA x) = x.JJ := by
  have := Fact.mk hFx.prime
  have := Fact.mk hFx.irreducible
  set out := radA (toAlgInst x.toSSQ)
  obtain ⟨-, hspan⟩ := hrad
  have hmemR : ∀ A ∈ out, (toAlgInst x.toSSQ).dec A ∈ (toAlgInst x.toSSQ).radSet := fun A hA => by
    rw [← hspan]; exact Submodule.subset_span ⟨A, hA, rfl⟩
  have hrec := fun A (hA : A ∈ out) => recoverL_spec (y := x.toSSQ) hFx hv (hmemR A hA).1
  apply le_antisymm
  · rw [spanP, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hw
    obtain ⟨h1, h2⟩ := hrec A hA
    have := (iotaE_mem_radSet_iff hFx hv h1).1 (h2 ▸ hmemR A hA)
    exact this
  · intro z hz
    have hzF : z ∈ x.toSSQ.F x.toSSQ.field.dec := radF_le_FAlg hz
    have hzR := (iotaE_mem_radSet_iff hFx hv hzF).2 hz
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
def LayInv (x : NormInst) (k : ℕ) (st : List FPair × List FPair) : Prop :=
  spanP x.field.dec x.n st.1 = x.JJ ^ (k + 1) ∧ (∀ b ∈ st.2, decPair x.field.dec x.n b ∈ x.JJ) ∧
    ∀ j, 1 ≤ j → j ≤ k → ∃ L : List FPair, (∀ b ∈ L, b ∈ st.2) ∧ spanP x.field.dec x.n L = x.JJ ^ j

theorem layStep_inv {x : NormInst} (hF : x.field.Valid) {R : List FPair}
    (hR : spanP x.field.dec x.n R = x.JJ) {k : ℕ} {st : List FPair × List FPair}
    (h : LayInv x k st) : LayInv x (k + 1) (layStep (x, R) st) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun b hb => ?_, fun j hj hjk => ?_⟩
  · simp only [layStep]
    rw [basisP_span hF, prodsP_span hF, h1, hR, ← pow_succ]
  · simp only [layStep, List.mem_append] at hb
    rcases hb with hb | hb
    · exact h2 b hb
    · have := mem_spanP (dec := x.field.dec) (n := x.n) hb
      rw [h1] at this
      exact radF_pow_le_radF (k + 1) (by omega) this
  · rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · obtain ⟨L, hL, hspan⟩ := h3 j hj (by omega)
      exact ⟨L, fun b hb => List.mem_append_left _ (hL b hb), hspan⟩
    · obtain rfl : j = k + 1 := by omega
      exact ⟨st.1, fun b hb => List.mem_append_right _ hb, h1⟩

/-- **The layer loop** produces bases of all `J^i`, `1 ≤ i ≤ 2n²`. -/
theorem layRun_inv {x : NormInst} (hF : x.field.Valid) {radA : AlgInst → List FMat}
    (hR : spanP x.field.dec x.n (radL radA x) = x.JJ) :
    LayInv x (2 * x.n * x.n) (layRun radA x) := by
  rw [layRun, loopFuel_eq_iterate]
  have e : (fun s : List FPair × List FPair => if (fun _ => false) s = true then s else
      layStep (x, radL radA x) s) = layStep (x, radL radA x) := by funext s; simp
  rw [e]
  have base : LayInv x 0 (basisP x.field x.n (radL radA x), []) :=
    ⟨by rw [basisP_span hF, hR, zero_add, pow_one], by simp, fun j hj hj0 => by omega⟩
  suffices ∀ k, LayInv x k ((layStep (x, radL radA x))^[k]
      (basisP x.field x.n (radL radA x), [])) from this _
  intro k
  induction k with
  | zero => exact base
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact layStep_inv hF hR ih

end GroupIso.W7ClOdd
