import GroupIso.F2Enc.TransMath

/-!
# Lifting answers from the visible image: corrections by the additive kernel

`transport:translation-kernel` ("Given the complete transporter from `0 + E`
to `y + E` in `J`, linear algebra and the group operations of Lemma `struct:additive-kernel`
compute `Trans_{G,α}(0, y)` with its full source stabilizer"), and `transport:local-size` ("Linear
equations in the computed additive kernels ..., including word lifts of the required
corrections").

* `fixE_spec`: if `α_h(z) - w ∈ P + E`, then `fixE` returns an element `k h` with `k ∈ K` and
  `α_{kh}(z) - w ∈ P`;
* `kerGensC_spec`: the products for the kernel vectors are elements of `K` with translation in
  `P`, and they generate every element of `K` with translation in `P` (the kernel of `τ` modulo
  `P`).
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  GroupIso.W4DMisc GroupIso.F1Deg2 GroupIso.Deg2.R4b

variable {S : GrpEncScheme} {I : QTMTSymInst S}

/-! ### The matrix with listed columns -/

theorem colsMat_mulVec {p : ℕ} (D : ℕ) (cols : List FVec) (x : Fin cols.length → ZMod p) :
    (decMat (decFp p) D cols.length (colsMat D cols)).mulVec x =
      ∑ j : Fin cols.length, x j • decVec (decFp p) D cols[j] := by
  ext i
  simp only [Matrix.mulVec, dotProduct, decMat, colsMat, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, decVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 2
  simp [List.getD_eq_getElem?_getD, i.2]

theorem cast_expo {p : ℕ} (γ : FVec) (i : ℕ) :
    ((expo p γ i : ℕ) : ZMod p) = decFp p (γ.getD i []) := by
  simp [expo, decFp, ZMod.natCast_mod]

theorem spanVecs_eq_range {K : Type*} [CommRing K] (dec : FElt → K) (n : ℕ) (l : List FVec) :
    spanVecs dec n l = Submodule.span K (Set.range fun j : Fin l.length => decVec dec n l[j]) := by
  unfold spanVecs
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact ⟨⟨j, hj⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, List.getElem_mem j.2, rfl⟩

theorem decVec_getD_mem {K : Type*} [CommRing K] (dec : FElt → K) (hdec : dec [] = 0) (n : ℕ)
    (l : List FVec) (j : ℕ) : decVec dec n (l.getD j []) ∈ spanVecs dec n l := by
  by_cases h : j < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact Submodule.subset_span ⟨_, List.getElem_mem h, rfl⟩
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
    have : decVec dec n ([] : FVec) = 0 := funext fun i => by simp [decVec, hdec]
    rw [this]; exact Submodule.zero_mem _

/-- Splitting a combination of the columns `vB ++ P`. -/
theorem cols_split {p : ℕ} (D : ℕ) (vB P : List FVec) (xf : ℕ → ZMod p) :
    (∑ j : Fin (vB ++ P).length, xf j • decVec (decFp p) D (vB ++ P)[j]) -
      ∑ j ∈ Finset.range vB.length, xf j • decVec (decFp p) D (vB.getD j []) ∈
      spanVecs (decFp p) D P := by
  have e0 : ∑ j : Fin (vB ++ P).length, xf j • decVec (decFp p) D (vB ++ P)[j] =
      ∑ j : Fin (vB ++ P).length, xf j • decVec (decFp p) D ((vB ++ P).getD j []) :=
    Finset.sum_congr rfl fun j _ => by rw [List.getD_eq_getElem _ _ j.2]; rfl
  rw [e0, Fin.sum_univ_eq_sum_range (fun j => xf j • decVec (decFp p) D ((vB ++ P).getD j [])),
    ← Finset.sum_range_add_sum_Ico _ (show vB.length ≤ (vB ++ P).length by simp)]
  have e : ∑ j ∈ Finset.range vB.length, xf j • decVec (decFp p) D ((vB ++ P).getD j []) =
      ∑ j ∈ Finset.range vB.length, xf j • decVec (decFp p) D (vB.getD j []) :=
    Finset.sum_congr rfl fun j hj => by
      rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hj)]
  rw [e, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  rw [List.getD_append_right _ _ _ _ (Finset.mem_Ico.1 hj).1]
  exact decVec_getD_mem _ (by simp [decFp]) D P _

/-! ### Sums over the products -/

section Comb

variable {π : I.H →* GL (Fin I.enc.c) I.enc.ef.K × Equiv.Perm (Fin I.B.m)}
  {η : π.ker →* Multiplicative (Fin I.a → ZMod I.B.field.p)}

theorem ηv_combH {bH : List I.H} (hbH : ∀ b ∈ bH, b ∈ π.ker) (t : ℕ) (n : ℕ → ℕ) :
    ηv π.ker η (combH bH t n) = ∑ i ∈ Finset.range t, (n i : ZMod I.B.field.p) • ηv π.ker η (bH.getD i 1) := by
  have hget : ∀ i, bH.getD i 1 ∈ π.ker := fun i => by
    rcases GroupIso.SLP.getD_mem_or bH i with h | h
    · exact hbH _ h
    · rw [h]; exact π.ker.one_mem
  induction t with
  | zero => simp [combH, ηv_one]
  | succ t ih =>
    rw [combH_succ, ηv_mul (combH_mem _ hbH t n) (π.ker.pow_mem (hget t) _), ηv_pow (hget t), ih,
      Finset.sum_range_succ, Nat.cast_smul_eq_nsmul]

end Comb

section Lam

variable {π : I.H →* GL (Fin I.enc.c) I.enc.ef.K × Equiv.Perm (Fin I.B.m)}
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) (ZMod I.B.field.p)}
  {ch : I.H → Fin I.B.D → ZMod I.B.field.p} [Fact I.B.field.p.Prime] {k : ℕ}
  (hv : I.ValidOver (decFp I.B.field.p) k) (hπ : I.PiOK π) (hρ : I.RepOK (decFp I.B.field.p) ρ)
  (hch : I.CocycleOK (decFp I.B.field.p) ρ ch)
  (hb1 : I.B.field.p ^ dimSum I.B.dims ≤ I.B.budget)
  (hb2 : I.enc.ef.p ^ eA (Iaux I) ≤ (Iaux I).base.budget)

local notation "Λ" => lam π ρ hb1 hv.ef hb2

include hch in
theorem ch_pow_ker {b : I.H} (hb : Λ b = 1) (n : ℕ) :
    ch (b ^ n) - (n : ZMod I.B.field.p) • ch b ∈ I.B.Psp (decFp I.B.field.p) := by
  induction n with
  | zero => simpa using ch_one_memS hch
  | succ n ih =>
    have h1 := ch_mul_ker hv hch hb1 hb2 (g := b ^ n) (h := b)
      (by rw [map_pow, hb, one_pow])
    rw [pow_succ]
    have e : ch (b ^ n * b) - ((n + 1 : ℕ) : ZMod I.B.field.p) • ch b =
        (ch (b ^ n * b) - (ch (b ^ n) + ch b)) + (ch (b ^ n) - (n : ZMod I.B.field.p) • ch b) := by
      push_cast; rw [add_smul, one_smul]; abel
    rw [e]
    exact Submodule.add_mem _ h1 ih

include hch in
theorem ch_combH {bH : List I.H} (hbH : ∀ b ∈ bH, Λ b = 1) (t : ℕ) (n : ℕ → ℕ) :
    ch (combH bH t n) - ∑ i ∈ Finset.range t, (n i : ZMod I.B.field.p) • ch (bH.getD i 1) ∈
      I.B.Psp (decFp I.B.field.p) := by
  have hget : ∀ i, Λ (bH.getD i 1) = 1 := fun i => by
    rcases GroupIso.SLP.getD_mem_or bH i with h | h
    · exact hbH _ h
    · rw [h, map_one]
  have hmem : ∀ t, Λ (combH bH t n) = 1 := fun t =>
    combH_mem (lam π ρ hb1 hv.ef hb2).ker (fun b hb => hbH b hb) t n
  induction t with
  | zero => simpa [combH] using ch_one_memS hch
  | succ t ih =>
    have h1 := ch_mul_ker hv hch hb1 hb2 (g := combH bH t n) (h := bH.getD t 1 ^ n t) (hmem t)
    have h2 := ch_pow_ker hv hch hb1 hb2 (hget t) (n t)
    rw [combH_succ, Finset.sum_range_succ]
    have e : ch (combH bH t n * bH.getD t 1 ^ n t) -
        (∑ i ∈ Finset.range t, (n i : ZMod I.B.field.p) • ch (bH.getD i 1) +
          (n t : ZMod I.B.field.p) • ch (bH.getD t 1)) =
        (ch (combH bH t n * bH.getD t 1 ^ n t) - (ch (combH bH t n) + ch (bH.getD t 1 ^ n t))) +
        (ch (combH bH t n) - ∑ i ∈ Finset.range t, (n i : ZMod I.B.field.p) • ch (bH.getD i 1)) +
        (ch (bH.getD t 1 ^ n t) - (n t : ZMod I.B.field.p) • ch (bH.getD t 1)) := by abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _ h1 ih) h2

variable {memb : PermGrp × List ℕ → Option SLP} {pres : QuotGrp → ElemsOut × List QuotGrp.Word}

include hv hch in
/-- The translations of the basis, modulo `P`. -/
theorem sum_vB_sub {bH : List I.H} (hB : List.Forall₂ (CRel ρ ch) (basis memb pres I) bH)
    (xf : ℕ → ZMod I.B.field.p) :
    (∑ i ∈ Finset.range (basis memb pres I).length, xf i • ch (bH.getD i 1)) -
      ∑ i ∈ Finset.range (vB memb pres I).length,
        xf i • decVec (decFp I.B.field.p) I.B.D ((vB memb pres I).getD i []) ∈
      I.B.Psp (decFp I.B.field.p) := by
  have hlen : (vB memb pres I).length = (basis memb pres I).length := by simp [vB]
  rw [hlen, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have hi' := Finset.mem_range.1 hi
  have hr := GroupIso.GroupIsoSec.CohomAlg2.forall₂_getD' hB (cRel_one hv hch) i
  have hv' : (vB memb pres I).getD i [] = ((basis memb pres I).getD i (cOne (par I))).2.2.2 := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hi'),
      List.getD_eq_getElem _ _ hi']
    simp [vB]
  rw [hv']
  have := Submodule.neg_mem _ hr.2.2.2
  rwa [neg_sub] at this

theorem combH_ker {bH : List I.H} (hBK : ∀ b ∈ bH, Λ b = 1) (t : ℕ) (n : ℕ → ℕ) :
    Λ (combH bH t n) = 1 :=
  MonoidHom.mem_ker.1 (combH_mem (lam π ρ hb1 hv.ef hb2).ker
    (fun b hb => MonoidHom.mem_ker.2 (hBK b hb)) t n)

include hv in
theorem decVec_resid {h : Car S} {h0 : I.H} (hh : CRel ρ ch h h0) (z w : FVec) :
    decVec (decFp I.B.field.p) I.B.D (resid I h z w) =
      (I.L ρ h0).mulVec (decVec (decFp I.B.field.p) I.B.D z) +
        decVec (decFp I.B.field.p) I.B.D h.2.2.2 - decVec (decFp I.B.field.p) I.B.D w := by
  unfold resid dimD
  rw [xlen_eq hv, decVec_vecAddP, decVec_vecAddP, decVec_matVecP, decMat_tensorMatS hh.2.1,
    decVec_vecNegP, ← sub_eq_add_neg]

include hv hρ hch in
/-- **The correction** (`transport:translation-kernel`): if `α_h(z) - w ∈ P + E`, then `fixE` returns an
element `g = k h`, `k ∈ K`, with `α_g(z) - w ∈ P`. -/
theorem fixE_spec {bH : List I.H} (hB : List.Forall₂ (CRel ρ ch) (basis memb pres I) bH)
    (hBK : ∀ b ∈ bH, Λ b = 1) {h : Car S} {h0 : I.H} (hh : CRel ρ ch h h0) (z w : FVec)
    (hmem : (I.L ρ h0).mulVec (decVec (decFp I.B.field.p) I.B.D z) + ch h0 -
      decVec (decFp I.B.field.p) I.B.D w ∈ Wp memb pres I) :
    ∃ g : I.H, CRel ρ ch (fixE memb pres I h z w) g ∧ Λ g = Λ h0 ∧
      (I.L ρ g).mulVec (decVec (decFp I.B.field.p) I.B.D z) + ch g -
        decVec (decFp I.B.field.p) I.B.D w ∈ I.B.Psp (decFp I.B.field.p) := by
  have hD : dimD I = I.B.D := xlen_eq hv
  set r := decVec (decFp I.B.field.p) I.B.D (resid I h z w)
  have hr : r = (I.L ρ h0).mulVec (decVec (decFp I.B.field.p) I.B.D z) + decVec (decFp I.B.field.p) I.B.D h.2.2.2 -
      decVec (decFp I.B.field.p) I.B.D w := decVec_resid hv hh z w
  -- the residual lies in `W'`
  have hrW : r ∈ Wp memb pres I := by
    have e : r = ((I.L ρ h0).mulVec (decVec (decFp I.B.field.p) I.B.D z) + ch h0 - decVec (decFp I.B.field.p) I.B.D w) +
        (decVec (decFp I.B.field.p) I.B.D h.2.2.2 - ch h0) := by rw [hr]; abel
    rw [e]
    exact Submodule.add_mem _ hmem (P_le_Wp hh.2.2.2)
  set cols := vB memb pres I ++ I.B.P
  -- a solution of the correction equation exists
  have hex : ∃ x : Fin cols.length → ZMod I.B.field.p,
      (decMat (decFp I.B.field.p) I.B.D cols.length (colsMat I.B.D cols)).mulVec x = -r := by
    have hW : Wp memb pres I = spanVecs (decFp I.B.field.p) I.B.D cols := by
      unfold Wp
      rw [GroupIso.W4DMisc.spanVecs_append, GroupIso.W4DMisc.spanVecs_append, sup_comm]
    have hneg : -r ∈ spanVecs (decFp I.B.field.p) I.B.D cols := hW ▸ Submodule.neg_mem _ hrW
    rw [spanVecs_eq_range, Submodule.mem_span_range_iff_exists_fun] at hneg
    obtain ⟨c, hc⟩ := hneg
    exact ⟨c, by rw [colsMat_mulVec]; exact hc⟩
  unfold fixE corrM corrN
  rw [hD]
  rcases hs : FpLA.solve I.B.field.p I.B.D cols.length (colsMat I.B.D cols) (vecNegP I.B.field.p I.B.D (resid I h z w)) with _ | γ
  · exfalso
    rw [FpLA.solve_eq_none_iff] at hs
    obtain ⟨x, hx⟩ := hex
    exact hs ⟨x, by rw [hx, decVec_vecNegP]⟩
  · obtain ⟨hsol, -⟩ := FpLA.solve_some hs
    rw [colsMat_mulVec, decVec_vecNegP] at hsol
    obtain ⟨k0, hk0def⟩ : ∃ k0, k0 = combH bH (basis memb pres I).length (expo I.B.field.p γ) :=
      ⟨_, rfl⟩
    have hk0 : Λ k0 = 1 := by
      rw [hk0def]
      exact combH_ker hv hb1 hb2 hBK _ _
    refine ⟨k0 * h0, hk0def ▸ cRel_mul hv hρ hch (cComb_rel hv hρ hch hB γ) hh,
      by rw [map_mul, hk0, one_mul], ?_⟩
    rw [L_eq_of_lam hv hb1 hb2 (h' := h0) (by rw [map_mul, hk0, one_mul])]
    set xf : ℕ → ZMod I.B.field.p := fun i => decFp I.B.field.p (γ.getD i [])
    have h1 := ch_mul_ker hv hch hb1 hb2 (h := h0) hk0
    have h2 := ch_combH hv hch hb1 hb2 hBK (basis memb pres I).length (expo I.B.field.p γ)
    rw [← hk0def] at h2
    have hcast : ∑ i ∈ Finset.range (basis memb pres I).length,
        ((expo I.B.field.p γ i : ℕ) : ZMod I.B.field.p) • ch (bH.getD i 1) =
        ∑ i ∈ Finset.range (basis memb pres I).length, xf i • ch (bH.getD i 1) :=
      Finset.sum_congr rfl fun i _ => by rw [cast_expo]
    rw [hcast] at h2
    have hlen : (vB memb pres I).length = (basis memb pres I).length := by simp [vB]
    have h3 := sum_vB_sub hv hch hB xf
    rw [hlen] at h3
    have h4 := cols_split I.B.D (vB memb pres I) I.B.P xf
    rw [hlen] at h4
    have hsol' : ∑ j : Fin (vB memb pres I ++ I.B.P).length,
        xf j • decVec (decFp I.B.field.p) I.B.D (vB memb pres I ++ I.B.P)[j] = -r := hsol
    rw [hsol'] at h4
    set sv := ∑ i ∈ Finset.range (basis memb pres I).length,
      xf i • decVec (decFp I.B.field.p) I.B.D ((vB memb pres I).getD i [])
    set sc := ∑ i ∈ Finset.range (basis memb pres I).length, xf i • ch (bH.getD i 1)
    have hPP : I.B.Psp (decFp I.B.field.p) = spanVecs (decFp I.B.field.p) I.B.D I.B.P := rfl
    rw [← hPP] at h4
    have e : (I.L ρ h0).mulVec (decVec (decFp I.B.field.p) I.B.D z) + ch (k0 * h0) -
        decVec (decFp I.B.field.p) I.B.D w =
        (ch (k0 * h0) - (ch k0 + ch h0)) + (ch k0 - sc) + (sc - sv) - (-r - sv) -
          (decVec (decFp I.B.field.p) I.B.D h.2.2.2 - ch h0) := by
      rw [hr]; abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1 h2)
      h3) h4) hh.2.2.2

end Lam

end GroupIso.F2Enc
