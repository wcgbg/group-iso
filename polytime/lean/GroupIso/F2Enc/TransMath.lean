import GroupIso.F2Enc.KerSpec

/-!
# Translations of the additive kernel

`prelim:translations-from-linear-kernel` (`transport:translation-kernel`, proof in Appendix): on `K = ker λ` the linear
action `L` is trivial, so `τ(k) = c_k` is additive modulo `P`, and `E = τ(K)` is an
`L(H)`-invariant subspace modulo `P` (`chK_mem`, `L_mem_Wp`). Here `W' = P + span(vB)` is the
denominator of the instance for `J` (`Jinst`), and `vB` lists the translations of the basis of
`K` (`basis_spec`).

* `rho_eq_of_lam`, `L_eq_of_lam`: `ρ` and `L` factor through `λ`.
* `combH`: the products `∏ b_i^{n_i}`; `cComb_rel`, `ηv_combH`, `ch_combH`.
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  GroupIso.W4DMisc GroupIso.F1Deg2 GroupIso.Deg2.R4b

variable {S : GrpEncScheme} {I : QTMTSymInst S}

/-! ### Products `∏ b_i^{n_i}` -/

/-- The product `∏_{i < t} b_i^{n_i}` in a group. -/
def combH {G : Type*} [Group G] (bs : List G) (t : ℕ) (n : ℕ → ℕ) : G :=
  (List.range t).foldl (fun acc i => acc * bs.getD i 1 ^ n i) 1

theorem combH_succ {G : Type*} [Group G] (bs : List G) (t : ℕ) (n : ℕ → ℕ) :
    combH bs (t + 1) n = combH bs t n * bs.getD t 1 ^ n t := by
  simp [combH, List.range_succ, List.foldl_append]

theorem combH_mem {G : Type*} [Group G] (K : Subgroup G) {bs : List G} (hbs : ∀ b ∈ bs, b ∈ K)
    (t : ℕ) (n : ℕ → ℕ) : combH bs t n ∈ K := by
  induction t with
  | zero => exact K.one_mem
  | succ t ih =>
    rw [combH_succ]
    refine K.mul_mem ih (K.pow_mem ?_ _)
    rcases GroupIso.SLP.getD_mem_or bs t with h | h
    · exact hbs _ h
    · rw [h]; exact K.one_mem

section Rel

variable {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) (ZMod I.B.field.p)}
  {ch : I.H → Fin I.B.D → ZMod I.B.field.p} [Fact I.B.field.p.Prime] {k : ℕ}
  (hv : I.ValidOver (decFp I.B.field.p) k) (hρ : I.RepOK (decFp I.B.field.p) ρ)
  (hch : I.CocycleOK (decFp I.B.field.p) ρ ch)

include hv hρ hch in
theorem cComb_rel {B : List (Car S)} {bH : List I.H} (hB : List.Forall₂ (CRel ρ ch) B bH)
    (γ : FVec) :
    CRel ρ ch (cComb (par I) B γ) (combH bH B.length (expo I.B.field.p γ)) := by
  unfold cComb
  have hpar : (par I).2.1 = I.B.field.p := rfl
  rw [hpar]
  generalize B.length = t
  induction t with
  | zero => exact cRel_one hv hch
  | succ t ih =>
    rw [combH_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine cRel_mul hv hρ hch ih (cPow_rel hv hρ hch ?_ _)
    exact GroupIso.GroupIsoSec.CohomAlg2.forall₂_getD' hB (cRel_one hv hch) t

end Rel

section Lam

variable {π : I.H →* GL (Fin I.enc.c) I.enc.ef.K × Equiv.Perm (Fin I.B.m)}
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) (ZMod I.B.field.p)}
  {ch : I.H → Fin I.B.D → ZMod I.B.field.p} [Fact I.B.field.p.Prime] {k : ℕ}
  (hv : I.ValidOver (decFp I.B.field.p) k) (hπ : I.PiOK π) (hρ : I.RepOK (decFp I.B.field.p) ρ)
  (hch : I.CocycleOK (decFp I.B.field.p) ρ ch)
  (hb1 : I.B.field.p ^ dimSum I.B.dims ≤ I.B.budget)
  (hb2 : I.enc.ef.p ^ eA (Iaux I) ≤ (Iaux I).base.budget)

local notation "Λ" => lam π ρ hb1 hv.ef hb2

theorem rho_eq_of_lam {h h' : I.H} (e : Λ h = Λ h') (i : ℕ) : ρ i h = ρ i h' := by
  have h1 : Λ (h⁻¹ * h') = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  have h2 := (lam_ker hb1 hv.ef hb2 h1).2 i
  calc ρ i h = ρ i h * ρ i (h⁻¹ * h') := by rw [h2, mul_one]
    _ = ρ i h' := by rw [← map_mul, mul_inv_cancel_left]

theorem L_eq_of_lam {h h' : I.H} (e : Λ h = Λ h') : I.L ρ h = I.L ρ h' := by
  unfold QTMTSymInst.L
  congr 1
  funext i
  exact rho_eq_of_lam hv hb1 hb2 e i

theorem L_ker {h : I.H} (e : Λ h = 1) : I.L ρ h = 1 := by
  rw [L_eq_of_lam hv hb1 hb2 (h' := 1) (by rw [e, map_one]), L_oneS]

/-- The denominator `W' = P + span(vB)`. -/
noncomputable def Wp (memb : PermGrp × List ℕ → Option SLP)
    (pres : QuotGrp → ElemsOut × List QuotGrp.Word) (I : QTMTSymInst S) :
    Submodule (ZMod I.B.field.p) (Fin I.B.D → ZMod I.B.field.p) :=
  spanVecs (decFp I.B.field.p) I.B.D (I.B.P ++ vB memb pres I)

variable {memb : PermGrp × List ℕ → Option SLP} {pres : QuotGrp → ElemsOut × List QuotGrp.Word}

theorem P_le_Wp : I.B.Psp (decFp I.B.field.p) ≤ Wp memb pres I := by
  unfold Wp QTMTInst.Psp
  rw [GroupIso.W4DMisc.spanVecs_append]
  exact le_sup_left

/-- The translations of carried elements of `K` lie in `W'`. -/
theorem ch_mem_Wp_of_rel {x : Car S} {h : I.H} (hx : CRel ρ ch x h) (hxB : x ∈ basis memb pres I) :
    ch h ∈ Wp memb pres I := by
  have h1 : decVec (decFp I.B.field.p) I.B.D x.2.2.2 ∈ Wp memb pres I := by
    unfold Wp
    rw [GroupIso.W4DMisc.spanVecs_append]
    refine Submodule.mem_sup_right (Submodule.subset_span ⟨x.2.2.2, ?_, rfl⟩)
    exact List.mem_map.2 ⟨x, hxB, rfl⟩
  have h2 := P_le_Wp (memb := memb) (pres := pres) hx.2.2.2
  have e : ch h = decVec (decFp I.B.field.p) I.B.D x.2.2.2 -
      (decVec (decFp I.B.field.p) I.B.D x.2.2.2 - ch h) := by abel
  rw [e]
  exact Submodule.sub_mem _ h1 h2

include hch in
/-- On `K`, `c` is additive modulo `P`. -/
theorem ch_mul_ker {g h : I.H} (hg : Λ g = 1) :
    ch (g * h) - (ch g + ch h) ∈ I.B.Psp (decFp I.B.field.p) := by
  have := hch.2.1 g h
  rwa [L_ker hv hb1 hb2 hg, Matrix.one_mulVec] at this

include hch in
theorem ch_inv_ker {g : I.H} (hg : Λ g = 1) : ch g⁻¹ + ch g ∈ I.B.Psp (decFp I.B.field.p) := by
  have := ch_inv_memS hch g
  rwa [L_ker hv hb1 hb2 (show Λ g⁻¹ = 1 by rw [map_inv, hg, inv_one]), Matrix.one_mulVec] at this

include hch in
/-- **The translations of `K` lie in `W'`** (`E ≤ W'`). -/
theorem chK_mem {s : I.H} (hs : s ∈ Subgroup.closure (imgS ρ ch (basis memb pres I)))
    (hsub : imgS ρ ch (basis memb pres I) ⊆ (lam π ρ hb1 hv.ef hb2).ker) : ch s ∈ Wp memb pres I ∧ Λ s = 1 := by
  induction hs using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨b, hb, hbx⟩ := hx
    exact ⟨ch_mem_Wp_of_rel hbx hb, hsub ⟨b, hb, hbx⟩⟩
  | one => exact ⟨P_le_Wp (ch_one_memS hch), map_one _⟩
  | mul x y _ _ hx hy =>
    refine ⟨?_, by rw [map_mul, hx.2, hy.2, mul_one]⟩
    have h1 := P_le_Wp (memb := memb) (pres := pres) (ch_mul_ker hv hch hb1 hb2 (h := y) hx.2)
    have e : ch (x * y) = (ch (x * y) - (ch x + ch y)) + ch x + ch y := by abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _ h1 hx.1) hy.1
  | inv x _ hx =>
    refine ⟨?_, by rw [map_inv, hx.2, inv_one]⟩
    have h1 := P_le_Wp (memb := memb) (pres := pres) (ch_inv_ker hv hch hb1 hb2 hx.2)
    have e : ch x⁻¹ = (ch x⁻¹ + ch x) - ch x := by abel
    rw [e]
    exact Submodule.sub_mem _ h1 hx.1

end Lam

end GroupIso.F2Enc
