import GroupIso.F2RepAlg.Two.Spec
import GroupIso.MTC.Alg.W7.Main

/-!
# One radical layer of the lifting: correctness, for an arbitrary `*`-stable subalgebra

The statements and proofs of `MTC/Alg/W7/Main.lean`, for an instance `x : GInst` whose basis
spans an arbitrary unital subalgebra `F` stable under the exchange-transpose involution
(`linear:represented-algebra-outputs`, "The represented-algebra outputs"), instead of the algebra `FAlg B` of
eq. (4.2): `x.FF = F`, `x.JJ = rad F` (`radS F`). Declarations that depend on `F` carry the
suffix `G` (the context `LCtx` becomes `LCtxG`); the algorithms are those of `W7MTC`.

`thm:matrix-tuple-now`. From the answer of the point affine transporter on `Q_i`:

* no element of `⟨S⟩` moves `0` to `δ(x_i)` modulo `ImSG`: then no solution modulo `J^{i+1}` exists
  (`LCtxG.none_spec`; every solution modulo `J^{i+1}` is `g⁻¹ x_i` with `g ∈ H_i`, and `R_i`
  acts trivially on `Q_i`);
* a witness `a` and generators of its source stabilizer: the corrected witness `(1 + y) a` gives
  the solution `x_{i+1}` (`LCtxG.sol_spec`), the corrected stabilizer generators and the generators
  `1 + t u` of `1 + KerSG` generate `H_{i+1}` modulo `1 + J^{i+1}` (`LCtxG.gen_spec`), and a succinct
  subset has at most `2 n² f` elements.

`layerAlg_specG` assembles them.
-/

namespace GroupIso.F2RepAlg

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W5MTC GroupIso.FqLA
  Matrix
  GroupIso.W7MTC


namespace LCtxG

variable {x : GInst} {i : ℕ} {fo : FlagOut} {w : FPair} {S : List FPair}
  (C : LCtxG x i fo w S)

include C in
theorem I'_le_Im : x.JJ ^ (i + 1) ≤ ImSG x i := fun z hz =>
  (C.Λ.mem_Im).2 ⟨0, C.Λ.I.zero_mem, z, hz, by simp⟩

include C in
theorem I'_le_I : x.JJ ^ (i + 1) ≤ x.JJ ^ i := radS_pow_succ_le i C.hi

include C in
theorem two_eq_zero (a : E x.n x.field.K) : a + a = 0 := C.Λ.add_self a

include C in
theorem sub_eq_add' (a b : E x.n x.field.K) : a - b = a + b := Layer'.sub_eq_add C.Λ a b

/-! ### No transporter -/

/-- **No solution** (`thm:matrix-tuple-now`): if no element of `⟨S⟩` moves `0` to `δ(y)` modulo `ImSG`,
the norm equation has no solution modulo `J^{i+1}`. -/
theorem none_spec (hnone : ∀ v ∈ C.Hm, Layer'.cR C.Λ v - C.δ ∉ ImSG x i) :
    ¬∃ y' : (E x.n x.field.K)ˣ, (y' : E x.n x.field.K) ∈ x.FF ∧
      estar x.n x.field.K y' * y' - x.hh ∈ x.JJ ^ (i + 1) := by
  rintro ⟨y', hy'F, hy'h⟩
  have hc : C.Λ.Cand x.hh y' := ⟨hy'F, inv_mem_FFG C.hx hy'F, C.I'_le_I hy'h⟩
  have hg0 := (C.Λ.cand_iff_mem_coset C.y_cand y').1 hc
  set g := (y' * C.y⁻¹)⁻¹
  have hg : g ∈ C.Λ.H := C.Λ.H.inv_mem hg0
  have hcg : Layer'.cR C.Λ g - C.δ ∈ ImSG x i := by
    apply C.I'_le_Im
    have e : Layer'.cR C.Λ g - C.δ = estar x.n x.field.K ↑C.y⁻¹ *
        (estar x.n x.field.K y' * y' - x.hh) * ↑C.y⁻¹ := by
      simp only [g, Layer'.cR, inv_inv, Units.val_mul, Layer.δ, C.Λ.σ.map_mul]
      change estar x.n x.field.K ↑C.y⁻¹ * estar x.n x.field.K ↑y' * (↑y' * ↑C.y⁻¹) - 1 -
        (estar x.n x.field.K ↑C.y⁻¹ * x.hh * ↑C.y⁻¹ - 1) = _
      noncomm_ring
    rw [e]
    exact C.Λ.I'_mul₃ (C.hx.2.2.1.star _ (inv_mem_FFG C.hx C.hyF)) (inv_mem_FFG C.hx C.hyF) hy'h
  have hgF := ((C.Λ.mem_H).1 hg)
  obtain ⟨v, hv, hgv⟩ := C.hgen g hgF.1 hgF.2.2
  have hvH := C.Hm_le hv
  have h1 := Layer'.cR_sub_mem_Im hg hvH hgv
  refine hnone v hv ?_
  have e : Layer'.cR C.Λ v - C.δ = (Layer'.cR C.Λ g - C.δ) - (Layer'.cR C.Λ g - Layer'.cR C.Λ v) := by
    abel
  rw [e]
  exact (ImSG x i).sub_mem hcg h1

/-! ### A witness and the stabilizer -/

/-- The decoded answer of the transporter: a witness `a` with `c(a) ≡ δ(y)` and units `us`
generating the elements `v` of `⟨S⟩` with `c(a v) ≡ δ(y)`, all modulo `ImSG`. -/
structure Out (wp : List ℕ) (gps : List (List ℕ)) where
  a : (E x.n x.field.K)ˣ
  ha : a ∈ C.Hm
  hTa : Layer'.cR C.Λ a - C.δ ∈ ImSG x i
  decA : decPair x.field.dec x.n (ofPermL x.field x.n C.M wp) = a
  us : List (E x.n x.field.K)ˣ
  hus : List.Forall₂ (fun gp (u : (E x.n x.field.K)ˣ) =>
    decPair x.field.dec x.n (ofPermL x.field x.n C.M gp) = ↑u) gps us
  husHm : ∀ u ∈ us, u ∈ C.Hm
  hstab : ∀ v ∈ C.Hm, (v ∈ Subgroup.closure {u | u ∈ us} ↔ Layer'.cR C.Λ (a * v) - C.δ ∈ ImSG x i)

/-- The decoded answer exists. -/
theorem exists_out {wp : List ℕ} {gps : List (List ℕ)}
    (h : TransOutSpec C.I.H (C.I.Trans x.field.dec C.linH C.chH) (some (wp, gps))) :
    Nonempty (Out C wp gps) := by
  obtain ⟨w', hw', hw'H, hw'T, gs', hgs', hgs'H, hcl⟩ := h
  have hw'H' := hw'H
  rw [C.H_eq] at hw'H'
  obtain ⟨a, haH, rfl⟩ := Subgroup.mem_map.1 hw'H'
  obtain ⟨us, hus, husH, rfl⟩ := C.exists_units hgs' hgs'H
  refine ⟨⟨a, haH, (C.mem_Trans haH).1 hw'T, C.decPair_ofPermL hw', us,
    hus.imp fun _ _ h => C.decPair_ofPermL h, husH, fun v hv => ?_⟩⟩
  have h1 : v ∈ Subgroup.closure {u | u ∈ us} ↔
      C.π v ∈ Subgroup.closure {g | g ∈ us.map C.π} := by
    rw [show {g | g ∈ us.map C.π} = C.π '' {u | u ∈ us} by ext; simp, ← MonoidHom.map_closure,
      Subgroup.mem_map_iff_mem C.π_injective]
  rw [h1]
  refine (hcl (C.π v)).trans ⟨fun h => ?_, fun h => ⟨C.π_mem hv, ?_⟩⟩
  · exact (C.mem_Trans (C.Hm.mul_mem haH hv)).1 (by rw [map_mul]; exact h.2)
  · have := (C.mem_Trans (C.Hm.mul_mem haH hv)).2 h
    rw [map_mul] at this
    exact this

variable {C} {wp : List ℕ} {gps : List (List ℕ)} (O : Out C wp gps)

theorem cR_twist_mem {u : (E x.n x.field.K)ˣ}
    (h : Layer'.cR C.Λ (O.a * u) - C.δ ∈ ImSG x i) : Layer'.cR C.Λ u ∈ ImSG x i := by
  have haH := C.Hm_le O.ha
  have h1 : C.Λ.twist O.a (Layer'.cR C.Λ u) ∈ ImSG x i := by
    have e : C.Λ.twist O.a (Layer'.cR C.Λ u) =
        (Layer'.cR C.Λ (O.a * u) - C.δ) - (Layer'.cR C.Λ O.a - C.δ) := by
      rw [Layer'.cR_mul]; abel
    rw [e]; exact (ImSG x i).sub_mem h O.hTa
  have h2 := C.Λ.twist_mem_Im (C.Λ.H.inv_mem haH) h1
  rwa [← Layer.twist_mul, inv_mul_cancel, Layer.twist_one] at h2

/-- The stabilizer generators have `c(u) ∈ ImSG`. -/
theorem cR_us_mem {u : (E x.n x.field.K)ˣ} (hu : u ∈ O.us) : Layer'.cR C.Λ u ∈ ImSG x i := by
  have huHm := O.husHm u hu
  exact cR_twist_mem O ((O.hstab u huHm).1 (Subgroup.subset_closure hu))

theorem decPair_corrL (hF : x.field.Valid) {e g : FPair} :
    decPair x.field.dec x.n (corrL x.field x.n fo e g) =
      (1 + decPair x.field.dec x.n (yOfL x.field x.n fo e)) * decPair x.field.dec x.n g := by
  rw [corrL, decPair_mulP hF, decPair_addP hF, decPair_oneP hF]

/-- **The correction of an element** (`thm:matrix-tuple-now`): if `decPair g = u ∈ H_i` and
`decPair e ∈ ImSG` with `decPair e = c(u) - t`, the corrected `corrL e g` decodes to a unit
`r u ∈ H_i`, `r ∈ 1 + J^i`, with `c(r u) ≡ t (mod J^{i+1})`. -/
theorem corr_spec {e g : FPair} {u : (E x.n x.field.K)ˣ} (hgu : decPair x.field.dec x.n g = u)
    (huH : u ∈ C.Λ.H) {t : E x.n x.field.K} (he : decPair x.field.dec x.n e = Layer'.cR C.Λ u - t)
    (heI : decPair x.field.dec x.n e ∈ ImSG x i) :
    ∃ r : (E x.n x.field.K)ˣ, decPair x.field.dec x.n (corrL x.field x.n fo e g) = ↑(r * u) ∧
      (r : E x.n x.field.K) - 1 ∈ x.JJ ^ i ∧ ((r⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ x.FF ∧
      Layer'.cR C.Λ (r * u) - t ∈ x.JJ ^ (i + 1) := by
  obtain ⟨hyI, w', hw', hew⟩ := C.yOf_spec heI
  set y := decPair x.field.dec x.n (yOfL x.field x.n fo e)
  obtain ⟨r, hr, hr'⟩ := C.Λ.unit y hyI
  refine ⟨r, ?_, by rw [hr]; simpa using hyI, hr', ?_⟩
  · rw [decPair_corrL C.hx.1, hgu, Units.val_mul, hr]
  · refine Layer'.cR_corr ((C.Λ.mem_Ker).1 (Layer'.cR_mem_Ker huH)).1 hyI hw' ?_ hr hr'
    rw [← he, hew]; rfl

include O in
/-- **The new solution** (`thm:matrix-tuple-now`). -/
theorem sol_spec : x.SolMod (i + 1)
    (mulP x.field x.n (invP x.field x.n (witL x.field x.n fo C.M x.h w wp)) w) := by
  have haH := C.Hm_le O.ha
  have he : decPair x.field.dec x.n (addP x.field x.n (cRawL x.field x.n (ofPermL x.field x.n C.M wp))
      (deltaL x.field x.n x.h w)) = Layer'.cR C.Λ O.a - C.δ := by
    rw [decPair_addP C.hx.1, C.decPair_cRawL' O.decA, C.decPair_delta, C.sub_eq_add']
  obtain ⟨r, hdec, -, hr', hcr⟩ := corr_spec O.decA haH he (he ▸ O.hTa)
  have hdec' : decPair x.field.dec x.n (witL x.field x.n fo C.M x.h w wp) = ↑(r * O.a) := hdec
  refine ⟨(r * O.a)⁻¹ * C.y, ?_, ?_, ?_⟩
  · rw [decPair_mulP C.hx.1, decPair_invP C.hx.1 hdec', C.hy, Units.val_mul]
  · rw [Units.val_mul, _root_.mul_inv_rev, Units.val_mul]
    exact x.FF.mul_mem (x.FF.mul_mem ((C.Λ.mem_H).1 haH).2.1 hr') C.hyF
  · exact Layer'.sol_of_cR (Λ := C.Λ) (h := x.hh) C.hyF hcr

/-! ### The generators -/

include O in
/-- Every element of `gensT` decodes to a unit of `H_{i+1}`. -/
theorem gensT_units {P : FPair} (hP : P ∈ gensT x.field x.n fo C.M x.budget gps) :
    ∃ k : (E x.n x.field.K)ˣ, decPair x.field.dec x.n P = k ∧ k ∈ C.Λ'.H := by
  rcases List.mem_append.1 hP with hP | hP
  · obtain ⟨gp, hgp, rfl⟩ := List.mem_map.1 hP
    obtain ⟨u, hu, hgu⟩ := forall₂_mem_left O.hus hgp
    have huH := C.Hm_le (O.husHm u hu)
    obtain ⟨r, hdec, hr1, hr', hcr⟩ := corr_spec hgu huH (t := 0)
      (by rw [C.decPair_cRawL' hgu, sub_zero]) (by rw [C.decPair_cRawL' hgu]; exact cR_us_mem O hu)
    refine ⟨r * u, hdec, (mem_lay_HG C.hx _).2 ⟨?_, ?_⟩⟩
    · rw [Units.val_mul]
      refine x.FF.mul_mem ?_ ((C.Λ.mem_H).1 huH).1
      have := C.Λ.I_le_F _ hr1
      simpa using x.FF.add_mem this x.FF.one_mem
    · have hF1 : ((r * u : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ C.Λ.F := by
        rw [Units.val_mul]
        refine C.Λ.F.mul_mem ?_ ((C.Λ.mem_H).1 huH).1
        have := C.Λ.I_le_F _ hr1
        simpa using C.Λ.F.add_mem this C.Λ.F.one_mem
      have hF2 : (((r * u)⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ C.Λ.F := by
        rw [_root_.mul_inv_rev, Units.val_mul]; exact C.Λ.F.mul_mem ((C.Λ.mem_H).1 huH).2.1 hr'
      have hcr' : Layer'.cR C.Λ (r * u) ∈ C.Λ.I' := by rw [sub_zero] at hcr; exact hcr
      exact (Layer'.cR_mem_I'_iff hF1 hF2).1 hcr'
  · rw [kerGensL, List.mem_flatten] at hP
    obtain ⟨l, hl, hPl⟩ := hP
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hPl
    set z := x.field.dec t • decPair x.field.dec x.n u
    have hzK : z ∈ KerSG x i := by
      refine (KerSG x i).smul_mem _ ?_
      rw [← spanP_kerLG C.hfo]
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hu
      exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨k, hk, hk'⟩ := C.Λ.unit z ((C.Λ.mem_Ker).1 hzK).1
    refine ⟨k, ?_, (mem_lay_HG C.hx _).2 ⟨?_, ?_⟩⟩
    · rw [decPair_addP C.hx.1, decPair_oneP C.hx.1, decPair_scaleP C.hx.1, hk]
    · rw [hk]; exact x.FF.add_mem x.FF.one_mem (C.Λ.I_le_F _ ((C.Λ.mem_Ker).1 hzK).1)
    · rw [hk]; exact Layer'.one_add_ker (Λ := C.Λ) hzK

variable {TU : List (E x.n x.field.K)ˣ}
  (hTU : List.Forall₂ (fun (P : FPair) (k : (E x.n x.field.K)ˣ) => decPair x.field.dec x.n P = ↑k)
    (gensT x.field x.n fo C.M x.budget gps) TU)
include hTU

omit O in
theorem mem_TU {P : FPair} (hP : P ∈ gensT x.field x.n fo C.M x.budget gps)
    {k : (E x.n x.field.K)ˣ} (hk : decPair x.field.dec x.n P = k) : k ∈ TU := by
  obtain ⟨k', hk', hPk'⟩ := forall₂_mem_left hTU hP
  rwa [show k = k' from Units.ext (hk.symm.trans hPk')]

include O in
theorem TU_le : Subgroup.closure {k | k ∈ TU} ≤ C.Λ'.H := by
  refine (Subgroup.closure_le _).2 fun k hk => ?_
  obtain ⟨P, hP, hPk⟩ := forall₂_mem_right hTU hk
  obtain ⟨k', hk', hk'H⟩ := gensT_units O hP
  rwa [show k = k' from Units.ext (hPk.symm.trans hk')]

/-- The corrected stabilizer generators are congruent to the stabilizer generators modulo
`J^i`. -/
theorem us_close {u : (E x.n x.field.K)ˣ} (hu : u ∈ O.us) :
    ∃ k ∈ Subgroup.closure {k | k ∈ TU}, (k : E x.n x.field.K) - u ∈ x.JJ ^ i := by
  obtain ⟨gp, hgp, hgu⟩ := forall₂_mem_right O.hus hu
  have huH := C.Hm_le (O.husHm u hu)
  obtain ⟨r, hdec, hr1, -, -⟩ := corr_spec hgu huH (t := 0)
    (by rw [C.decPair_cRawL' hgu, sub_zero]) (by rw [C.decPair_cRawL' hgu]; exact cR_us_mem O hu)
  have hP : corrL x.field x.n fo (cRawL x.field x.n (ofPermL x.field x.n C.M gp))
      (ofPermL x.field x.n C.M gp) ∈ gensT x.field x.n fo C.M x.budget gps :=
    List.mem_append_left _ (List.mem_map_of_mem hgp)
  refine ⟨r * u, Subgroup.subset_closure (mem_TU hTU hP hdec), ?_⟩
  have e : ((r * u : (E x.n x.field.K)ˣ) : E x.n x.field.K) - u = (↑r - 1) * ↑u := by
    rw [Units.val_mul]; noncomm_ring
  rw [e]
  exact C.Λ.I_mul_right _ ((C.Λ.mem_H).1 huH).1 _ hr1

omit O in
/-- The kernel generators: every `1 + t u` with `u ∈ kerL`, `t ∈ F_q` lies in `⟨TU⟩`, when
`q ≤ budget`. -/
theorem ker_mem (hq : x.field.p ^ x.field.deg ≤ x.budget) {u : FPair} (hu : u ∈ kerL fo)
    (t : x.field.K) {k : (E x.n x.field.K)ˣ}
    (hk : (k : E x.n x.field.K) = 1 + t • decPair x.field.dec x.n u) :
    k ∈ Subgroup.closure {k | k ∈ TU} := by
  have hF := C.hx.1
  set idx := (theta hF 1).symm (fun _ => t)
  have hidx : (idx : ℕ) < capPow x.field.p x.field.deg x.budget := by
    have h1 : (idx : ℕ) < x.field.p ^ x.field.deg := by simpa using idx.2
    rw [capPow_eq, min_eq_right hq]
    exact h1
  have hfe : (fieldElts x.field x.budget).getD idx [] = (ptL x.field 1 idx).getD 0 [] := by
    rw [fieldElts, List.getD_eq_getElem _ _ (by simpa using hidx), List.getElem_map,
      List.getElem_range]
  have hdec : x.field.dec ((ptL x.field 1 idx).getD 0 []) = t := by
    have h := congrFun (decVec_ptL hF 1 idx) 0
    rw [Equiv.apply_symm_apply] at h
    exact h
  have hmemfe : (ptL x.field 1 idx).getD 0 [] ∈ fieldElts x.field x.budget := by
    rw [← hfe, List.getD_eq_getElem _ _ (by simpa [fieldElts] using hidx)]
    exact List.getElem_mem _
  have hP : addP x.field x.n (oneP x.field x.n) (scaleP x.field x.n ((ptL x.field 1 idx).getD 0 [])
      u) ∈ gensT x.field x.n fo C.M x.budget gps := by
    refine List.mem_append_right _ ?_
    rw [kerGensL, List.mem_flatten]
    exact ⟨_, List.mem_map_of_mem hu, List.mem_map_of_mem hmemfe⟩
  refine Subgroup.subset_closure (mem_TU hTU hP ?_)
  rw [decPair_addP hF, decPair_oneP hF, decPair_scaleP hF, hdec, hk]

include O in
/-- **Generation** (`thm:matrix-tuple-now`): every `g ∈ H_{i+1}` is congruent modulo `J^{i+1}` to an
element of the group generated by the corrected stabilizer generators and the kernel
generators. -/
theorem gen_close {g : (E x.n x.field.K)ˣ} (hg : g ∈ C.Λ'.H) :
    ∃ w0 ∈ Subgroup.closure {k | k ∈ TU}, (g : E x.n x.field.K) - w0 ∈ x.JJ ^ (i + 1) := by
  rcases Nat.eq_zero_or_pos x.n with hn | hn
  · refine ⟨1, Subgroup.one_mem _, ?_⟩
    have : Subsingleton (E x.n x.field.K) := by
      rw [hn]; infer_instance
    rw [Subsingleton.elim ((g : E x.n x.field.K) - ↑(1 : (E x.n x.field.K)ˣ)) 0]
    exact Submodule.zero_mem _
  have hq : x.field.p ^ x.field.deg ≤ x.budget := by
    refine le_trans (Nat.pow_le_pow_right C.hx.1.p_pos ?_) C.hx.2.2.2
    exact Nat.le_mul_of_pos_right _ hn
  have hgH : g ∈ C.Λ.H := lay_H_leG C.hx C.hi hg
  have hgF := (C.Λ.mem_H).1 hgH
  obtain ⟨v, hv, hgv⟩ := C.hgen g hgF.1 hgF.2.2
  have hvH := C.Hm_le hv
  -- `v` stabilizes `0` modulo `ImSG`
  have hcg : Layer'.cR C.Λ g ∈ ImSG x i := by
    refine C.I'_le_Im ?_
    have h := (Layer'.cR_mem_I'_iff hgF.1 hgF.2.1).2 ((mem_lay_HG C.hx _).1 hg).2
    exact h
  have hcv : Layer'.cR C.Λ v ∈ ImSG x i := by
    have h1 := Layer'.cR_sub_mem_Im hgH hvH hgv
    have e : Layer'.cR C.Λ v = Layer'.cR C.Λ g - (Layer'.cR C.Λ g - Layer'.cR C.Λ v) := by abel
    rw [e]; exact (ImSG x i).sub_mem hcg h1
  have hav : Layer'.cR C.Λ (O.a * v) - C.δ ∈ ImSG x i := by
    have e : Layer'.cR C.Λ (O.a * v) - C.δ =
        C.Λ.twist O.a (Layer'.cR C.Λ v) + (Layer'.cR C.Λ O.a - C.δ) := by
      rw [Layer'.cR_mul]; abel
    rw [e]
    exact (ImSG x i).add_mem (C.Λ.twist_mem_Im (C.Hm_le O.ha) hcv) O.hTa
  have hvus := (O.hstab v hv).2 hav
  -- transfer to the corrected generators
  have hus_H : ∀ u ∈ O.us, u ∈ C.Λ.H := fun u hu => C.Hm_le (O.husHm u hu)
  obtain ⟨v', hv', hv'v⟩ := Layer'.exists_close hus_H ((TU_le O hTU).trans (lay_H_leG C.hx C.hi))
    (fun u hu => us_close O hTU hu) v hvus
  have hv'H : v' ∈ C.Λ'.H := TU_le O hTU hv'
  have hv'F := (C.Λ.mem_H).1 (lay_H_leG C.hx C.hi hv'H)
  set r' := v'⁻¹ * g
  set y := (r' : E x.n x.field.K) - 1
  have hyI : y ∈ x.JJ ^ i := by
    have e : y = ↑v'⁻¹ * (((g : E x.n x.field.K) - v) - ((v' : E x.n x.field.K) - v)) := by
      simp only [y, r', Units.val_mul, mul_sub, Units.inv_mul]; abel
    rw [e]
    exact C.Λ.I_mul_left _ hv'F.2.1 _ ((x.JJ ^ i).sub_mem hgv hv'v)
  have hr'H : r' ∈ C.Λ'.H := C.Λ'.H.mul_mem (C.Λ'.H.inv_mem hv'H) hg
  have hyK : y ∈ KerSG x i := by
    refine Layer'.mem_Ker_of (Λ := C.Λ) hyI ?_
    rw [show 1 + y = (r' : E x.n x.field.K) by simp [y]]
    exact ((mem_lay_HG C.hx _).1 hr'H).2
  -- `y` in terms of `kerL`
  rw [← spanP_kerLG C.hfo] at hyK
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hyK
  set zs : Fin (kerL fo).length → E x.n x.field.K :=
    fun k => t k • decPair x.field.dec x.n (kerL fo)[(k : ℕ)]
  have hzI : ∀ k, zs k ∈ C.Λ.I := fun k => by
    have hzK : zs k ∈ KerSG x i := by
      refine (KerSG x i).smul_mem _ ?_
      rw [← spanP_kerLG C.hfo]
      exact Submodule.subset_span ⟨k, rfl⟩
    exact ((C.Λ.mem_Ker).1 hzK).1
  have hf : ∀ k, ∃ f : (E x.n x.field.K)ˣ, (f : E x.n x.field.K) = 1 + zs k ∧
      f ∈ Subgroup.closure {k | k ∈ TU} := fun k => by
    obtain ⟨f, hf, -⟩ := C.Λ.unit (zs k) (hzI k)
    exact ⟨f, hf, ker_mem hTU hq (List.getElem_mem _) (t k) hf⟩
  choose f hfz hfm using hf
  set P := (List.ofFn f).prod
  have hPm : P ∈ Subgroup.closure {k | k ∈ TU} :=
    Subgroup.list_prod_mem _ fun a ha => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
      exact hfm k
  have hPval : (P : E x.n x.field.K) = ((List.ofFn zs).map fun z => 1 + z).prod := by
    rw [show (P : E x.n x.field.K) = Units.coeHom _ P from rfl, map_list_prod, List.map_ofFn,
      List.map_ofFn]
    refine congrArg (fun l => List.prod l) (congrArg List.ofFn (funext fun k => ?_))
    exact hfz k
  have hprod := Layer'.prod_one_add_sub (Λ := C.Λ) (List.ofFn zs) fun z hz => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hz
    exact hzI k
  have hsum : ∑ k, zs k = y := ht
  rw [List.sum_ofFn, hsum, ← hPval] at hprod
  refine ⟨v' * P, Subgroup.mul_mem _ hv' hPm, ?_⟩
  have e : (g : E x.n x.field.K) - ↑(v' * P) = -(↑v' * (↑P - (1 + y))) := by
    have hg' : (g : E x.n x.field.K) = ↑v' * (1 + y) := by
      simp only [y, r', Units.val_mul, add_sub_cancel, ← mul_assoc, Units.mul_inv, one_mul]
    rw [hg', Units.val_mul]; noncomm_ring
  rw [e]
  exact (x.JJ ^ (i + 1)).neg_mem (C.Λ.I'_mul_left _ hv'F.1 _ hprod)

end LCtxG

end GroupIso.F2RepAlg

namespace GroupIso.F2RepAlg

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W5MTC GroupIso.FqLA
  Matrix
  GroupIso.W7MTC

/-- **Correctness of one layer** (`thm:matrix-tuple-now`): from correct algorithms for `layer_flag`,
the point affine transporter and succinct generating sets, `layerAlg` satisfies the
specification of `layer_step`. -/
theorem layerAlg_specG {flA : NormInst × ℕ → FlagOut} {atA : ATInst → TransOut} {sg : SgPAlg}
    (hfl : ∀ (x : GInst) (i : ℕ), x.Valid → 1 ≤ i → FlagSpecG x i (flA (x, i)))
    (hat : ∀ I : ATInst, I.ValidFq → I.SpecFq (atA I))
    (hsg : GroupIso.GroupIsoSec.SmallSubsetAlg.SgSpec sg)
    {x : GInst} {i : ℕ} {w : FPair} {S : List FPair} (hx : x.Valid) (hi : 1 ≤ i)
    (hw : x.SolMod i w) (hS : x.GensMod i S) :
    x.LayerSpec i (layerAlg flA atA sg (x, i, w, S)) := by
  set fo := flA (x, i) with hfo_def
  let C : LCtxG x i fo w S := LCtxG.mk' hx hi (hfl x i hx hi) hw hS
  have hspec := hat _ C.validFq C.linH C.linOK C.chH C.cocOK
  show x.LayerSpec i ((atA (atInst x fo w S)).elim (none, [])
    (finishL x.field x.n fo sg (numP x.field x.n x.budget) x.budget x.h w))
  rcases hout : atA (atInst x fo w S) with _ | ⟨wp, gps⟩
  · rw [hout] at hspec
    exact C.none_spec fun v hv h => hspec (C.π v) (C.π_mem hv) ((C.mem_Trans hv).2 h)
  rw [hout] at hspec
  obtain ⟨O⟩ := C.exists_out hspec
  set T := gensT x.field x.n fo C.M x.budget gps with hT
  obtain ⟨TU, hTU⟩ := exists_forall₂ (R := fun (P : FPair) (k : (E x.n x.field.K)ˣ) =>
    decPair x.field.dec x.n P = ↑k) (l := T) fun P hP =>
      (LCtxG.gensT_units O hP).imp fun _ hk => hk.1
  have hperm2 : List.Forall₂ (fun l k => PermRep C.M l (C.π k))
      (T.map (permP x.field x.n C.M)) TU := by
    rw [List.forall₂_map_left_iff]
    exact hTU.imp fun _ _ h => C.permRep_permP h
  have hperms : PermsOK C.M (T.map (permP x.field x.n C.M)) := fun l hl => by
    obtain ⟨k, -, h⟩ := forall₂_mem_left hperm2 hl
    exact ⟨_, h⟩
  obtain ⟨hidx, hlen, hcl⟩ := hsg C.M (T.map (permP x.field x.n C.M)) hperms
  set idx := sg (C.M, T.map (permP x.field x.n C.M))
  set Tout := idx.map fun k => T.getD k ([], [])
  have hToutT : ∀ P ∈ Tout, P ∈ T := fun P hP => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hP
    have hk' : k < T.length := by simpa using hidx k hk
    rw [List.getD_eq_getElem _ _ hk']
    exact List.getElem_mem _
  obtain ⟨gsO, hgsO⟩ := exists_forall₂ (R := fun (P : FPair) (k : (E x.n x.field.K)ˣ) =>
    decPair x.field.dec x.n P = ↑k) (l := Tout) fun P hP =>
      (LCtxG.gensT_units O (hToutT P hP)).imp fun _ hk => hk.1
  have hgsO_TU : ∀ u ∈ gsO, u ∈ TU := fun u hu => by
    obtain ⟨P, hP, hPu⟩ := forall₂_mem_right hgsO hu
    exact LCtxG.mem_TU hTU (hToutT P hP) hPu
  -- the generated groups agree
  have hgen_eq : genGroup C.M (T.map (permP x.field x.n C.M)) =
      (Subgroup.closure {k | k ∈ TU}).map C.π := genGroup_eq_map hperm2
  have hset : {g | ∃ k ∈ idx, decPerm C.M ((T.map (permP x.field x.n C.M)).getD k []) = g} =
      C.π '' {u | u ∈ gsO} := by
    ext g
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : k < T.length := by simpa using hidx k hk
      have hP : T.getD k ([], []) ∈ Tout := List.mem_map_of_mem hk
      obtain ⟨u, hu, hPu⟩ := forall₂_mem_left hgsO hP
      refine ⟨u, hu, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map,
        decPerm_eq (C.permRep_permP (by rwa [← List.getD_eq_getElem _ ([], []) hk']))]
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨P, hP, hPu⟩ := forall₂_mem_right hgsO hu
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hP
      have hk' : k < T.length := by simpa using hidx k hk
      refine ⟨k, hk, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map,
        decPerm_eq (C.permRep_permP (by rwa [← List.getD_eq_getElem _ ([], []) hk']))]
  have hcl_eq : Subgroup.closure {u | u ∈ gsO} = Subgroup.closure {k | k ∈ TU} := by
    apply Subgroup.map_injective C.π_injective
    rw [MonoidHom.map_closure, ← hset, hcl, hgen_eq]
  show x.SolMod (i + 1) _ ∧ x.GensMod (i + 1) Tout ∧ Tout.length ≤ x.genBound
  refine ⟨LCtxG.sol_spec O, ⟨gsO, hgsO, fun u hu => ?_, fun g hgF hgh => ?_⟩, ?_⟩
  · have hH := LCtxG.TU_le O hTU (Subgroup.subset_closure (hgsO_TU u hu))
    exact (mem_lay_HG hx _).1 hH
  · have hg : g ∈ C.Λ'.H := (mem_lay_HG hx _).2 ⟨hgF, hgh⟩
    obtain ⟨w0, hw0, hgw0⟩ := LCtxG.gen_close O hTU hg
    exact ⟨w0, hcl_eq ▸ hw0, hgw0⟩
  · have h1 : Tout.length = idx.length := List.length_map _
    have h2 : Nat.card (genGroup C.M (T.map (permP x.field x.n C.M))) =
        Nat.card (Subgroup.closure {k | k ∈ TU}) := by
      rw [hgen_eq]; exact Subgroup.card_map_of_injective C.π_injective
    have h3 := C.card_le (Subgroup.closure {k | k ∈ TU})
    rw [h1, NormInst.genBound]
    calc idx.length ≤ Nat.log 2 (Nat.card (genGroup C.M (T.map (permP x.field x.n C.M)))) := hlen
      _ ≤ Nat.log 2 (2 ^ (2 * x.n * x.n * x.field.deg)) := Nat.log_mono_right (h2 ▸ h3)
      _ = 2 * x.n * x.n * x.field.deg := Nat.log_pow (by norm_num) _

end GroupIso.F2RepAlg
