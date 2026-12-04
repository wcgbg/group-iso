import GroupIso.GroupIsoSec.CohomTransport.Grade.Transfer

/-!
# Bases of the levels of the fixed-point filtration

`group:reduction-to-trivial-coefficients`: the filtration `B_0 = 0`, `B_{t+1}/B_t = (B/B_t)^Q` of the coefficients, at the
level of `N_B` (`Filt.NBi`): `NBi 0 = P_B` and `NBi (t+1) = {v ∈ N_B : q v - v ∈ NBi t for all q}`.
Bases are computed level by level by elimination, from the matrices `L_q` of all `q ∈ Q`
(`lqAll`).

* `nbiA`: the matrix of `v ↦ (q ↦ L_q v - v)`, with values listed as a `1`-cochain.
* `nbiStep`, `nbiList`: one level from the previous one, and the level `t`.
* `spanVecs_nbiList`: the list spans `NBi t`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable Matrix
open GroupIso.GroupIsoSec.CohomAlg2.Filt

/-! ### Definitions -/

/-- The `(n D) × D` matrix of `v ↦ (q ↦ L_q v - v)`, row `q D + a` holding row `a` of `L_q - 1`. -/
def nbiA (p n D : ℕ) (lq : List FMat) : FMat :=
  (List.range (n * D)).map fun k => (List.range D).map fun b =>
    [md p (elt (lq.getD (k / D) []) (k % D) b + (p - md p (if k % D = b then 1 else 0)))]

/-- The next level: a basis of `{v ∈ span NB : L_q v - v ∈ span B for all q}`, truncated to `D`
vectors in normal form (which changes nothing for a prime `p`, and bounds the size of the levels on
every input). -/
def nbiStep (p n D : ℕ) (lq : List FMat) (NB B : List FVec) : List FVec :=
  ((FpLA.spanBasis p D (preimSpan p (n * D) D NB (nbiA p n D lq)
    ((indGens n B).map (flatC D n)))).take D).map (normVecP p D)

/-- A basis of the level `t`. -/
def nbiList (p n D : ℕ) (lq : List FMat) (NB PB : List FVec) (t : ℕ) : List FVec :=
  (List.range t).foldl (fun B _ => nbiStep p n D lq NB B) (FpLA.spanBasis p D PB)

/-! ### Correctness -/

section Spec

/-- A basis of a span in `F_p^D` has at most `D` vectors. -/
theorem spanBasis_take {p : ℕ} [Fact p.Prime] (D : ℕ) (vs : List FVec) :
    (FpLA.spanBasis p D vs).take D = FpLA.spanBasis p D vs := by
  refine List.take_of_length_le ?_
  have h := (FpLA.spanBasis_linearIndependent (p := p) D vs).fintype_card_le_finrank
  rwa [Fintype.card_fin, Module.finrank_fin_fun] at h

theorem one_eq_pow_one (n : ℕ) : n = n ^ 1 := (pow_one n).symm

theorem nbiA_mulVec {p : ℕ} [Fact p.Prime] (n D : ℕ) (lq : List FMat) (v : Fin D → ZMod p)
    (k : Fin (n * D)) (hD : 0 < D) :
    (decMat (decFp p) (n * D) D (nbiA p n D lq) *ᵥ v) k =
      (decMat (decFp p) D D (lq.getD (k / D) []) *ᵥ v) ⟨k % D, Nat.mod_lt _ hD⟩ -
        v ⟨k % D, Nat.mod_lt _ hD⟩ := by
  set c : Fin D := ⟨k % D, Nat.mod_lt _ hD⟩
  have hv : v c = ∑ b : Fin D, ((if (k : ℕ) % D = (b : ℕ) then 1 else 0 : ℕ) : ZMod p) * v b := by
    rw [Finset.sum_eq_single c (fun b _ hb => by
      rw [ite_eq_right (fun h => hb (Fin.ext h.symm)), Nat.cast_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [c]
  rw [hv]
  simp only [Matrix.mulVec, dotProduct, decMat, nbiA]
  rw [getD_map_range _ _ k.2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [getD_map_range _ _ b.2, decFp_singleton, cast_md, Nat.cast_add,
    Nat.cast_sub (md_le p _), cast_md, ZMod.natCast_self, zero_sub, ← sub_eq_add_neg, sub_mul]
  rfl

variable {I : CohomTransInst} (hI : I.Valid) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))} {lq : List FMat}
  (hlq : ∀ q : TableGroup I.base.Q, decMat (decFp I.base.p) I.D I.D (lq.getD q.1 []) =
    I.LQ hQ ρ q)
include hI hlq

/-- The matrix `nbiA`, read as `1`-cochains: `v ↦ (q ↦ L_q v - v)`. -/
theorem cochEquiv_nbiA (v : I.Vec) (q : Fin 1 → TableGroup I.base.Q) :
    cochEquiv (T := I.base.Q) (p := I.base.p) (D := I.D) (i := 1) (by norm_num)
      (one_eq_pow_one _)
      (decMat (decFp I.base.p) (I.base.Q.length * I.D) I.D
        (nbiA I.base.p I.base.Q.length I.D lq) *ᵥ v) q = I.LQ hQ ρ (q 0) *ᵥ v - v := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  funext a
  have hD : 0 < I.D := Fin.pos a
  rw [cochEquiv_apply, nbiA_mulVec _ _ _ _ _ hD]
  have hidx : ((flatEquiv (n := I.base.Q.length) (i := 1) (D := I.D) (by norm_num)
      (one_eq_pow_one _) (q, a) : Fin _) : ℕ) = Fin.val (n := I.base.Q.length) (q 0) * I.D + a := by
    rw [flatEquiv_apply, cochainIndex_oneT]
  have ha := a.2
  have e1 : ((flatEquiv (n := I.base.Q.length) (i := 1) (D := I.D) (by norm_num)
      (one_eq_pow_one _) (q, a) : Fin _) : ℕ) / I.D = Fin.val (n := I.base.Q.length) (q 0) := by
    rw [hidx, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
  have e2 : (⟨((flatEquiv (n := I.base.Q.length) (i := 1) (D := I.D) (by norm_num)
      (one_eq_pow_one _) (q, a) : Fin _) : ℕ) % I.D, Nat.mod_lt _ hD⟩ : Fin I.D) = a := by
    refine Fin.ext ?_
    simp only
    rw [hidx, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  rw [e1, e2, hlq (q 0)]
  rfl

/-- **One level from the previous one.** -/
theorem spanVecs_nbiStep {t : ℕ} {B : List FVec} (hB : spanVecs (decFp I.base.p) I.D B =
    NBi I hQ ρ t) :
    spanVecs (decFp I.base.p) I.D (nbiStep I.base.p I.base.Q.length I.D lq I.NB B) =
      NBi I hQ ρ (t + 1) := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [nbiStep, spanVecs_map _ _ LinearMap.id (fun v _ => decVec_normVecP _ _),
    Submodule.map_id, spanBasis_take, FpLA.spanBasis_span, spanVecs_preimSpan]
  have hspan := map_spanVecs_flatC (T := I.base.Q) (p := I.base.p) (D := I.D) (i := 1)
    (by norm_num) (one_eq_pow_one _) (indGens I.base.Q.length B)
  rw [span_indGens (by norm_num) (one_eq_pow_one _), hB] at hspan
  ext v
  simp only [Submodule.mem_inf, Submodule.mem_comap, Matrix.mulVecLin_apply]
  have key : ∀ w, w ∈ spanVecs (decFp I.base.p) (I.base.Q.length * I.D)
      ((indGens I.base.Q.length B).map (flatC I.D I.base.Q.length)) ↔
      cochEquiv (T := I.base.Q) (p := I.base.p) (D := I.D) (i := 1) (by norm_num)
        (one_eq_pow_one _) w ∈ valSub (NBi I hQ ρ t) := by
    intro w
    rw [← hspan, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  rw [key, mem_valSub]
  simp only [cochEquiv_nbiA hI hlq]
  constructor
  · rintro ⟨hN, hq⟩
    exact ⟨hN, fun q => hq fun _ => q⟩
  · rintro ⟨hN, hq⟩
    exact ⟨hN, fun q => hq (q 0)⟩

/-- **The level `t`.** -/
theorem spanVecs_nbiList (t : ℕ) :
    spanVecs (decFp I.base.p) I.D (nbiList I.base.p I.base.Q.length I.D lq I.NB I.PB t) =
      NBi I hQ ρ t := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  induction t with
  | zero =>
    simp only [nbiList, List.range_zero, List.foldl_nil, FpLA.spanBasis_span]
    rfl
  | succ t ih =>
    rw [nbiList, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact spanVecs_nbiStep hI hlq ih

end Spec

end GroupIso.GroupIsoSec.CohomAlg3
