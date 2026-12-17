import GroupIso.MTC.Alg.W7.FlagSpanP
import GroupIso.MTC.Leaves.SSQGlueSpec

/-!
# The radical powers and the obstruction flag of one layer: the radical

`thm:matrix-tuple-now` ("Compute `J = rad F`"), by `struct:algebra` on the restriction of scalars
(`lem:semisimple-quotient`). For a valid instance and the output `Q` of the quotient algorithm
(`QuotOK`), `radL` spans `J = ker π` (`spanP_radL`): an element of `F` is `Σ_s c_s c_s'`
(`c_s = θ^k b_l`, `c ∈ F_2^L`), with `π = Σ_s c_s π(c_s)`, which vanishes exactly for `c` in the
kernel of the equations `radEqs`.
-/

namespace GroupIso.W7MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W5MTC GroupIso.FqLA
  Matrix

theorem radEqs_rhs (F : FieldPres) (Q : AlgInst.QuotOut) : ∀ eq ∈ radEqs F Q, eq.2 = [0] := by
  intro eq heq
  simp only [radEqs, liftEqs, List.mem_flatMap, List.mem_map, List.mem_range] at heq
  obtain ⟨j, _, r, _, c, _, k, _, rfl⟩ := heq
  simp [red_nil]

theorem decVec_radEqs_rhs (F : FieldPres) (Q : AlgInst.QuotOut) :
    decVec (decFp F.p) (radEqs F Q).length ((radEqs F Q).map Prod.snd) = 0 := by
  funext b
  rw [decVec, getD_map_of_lt _ _ _ b.isLt, radEqs_rhs F Q _ (List.getElem_mem b.isLt)]
  exact decFp_zero _

theorem decT_nil (Q : AlgInst.QuotOut) (p : ℕ) : QO.decT Q p [] = 0 := by
  funext j
  ext r c
  simp [QO.decT, decMat]

variable {x : SSQInst}

/-- **`radL` spans `J`**, for a valid instance and a correct quotient (over an `SSQInst`). -/
theorem span_radL (hF : x.field.Valid) (hv : x.ValidOver x.field.dec x.field.p x.field.deg)
    {Q : AlgInst.QuotOut} (hQ : QuotOK x Q) :
    Submodule.span x.field.K {v | ∃ b ∈ radL x.field x.n x.basis Q, decPair x.field.dec x.n b = v}
      = x.J x.field.dec := by
  classical
  obtain ⟨-, -, hQfield, hQlen, -, π, himg, -, -, -, hπker⟩ := hQ
  have := Fact.mk hF.prime
  set E0 := radEqs x.field Q with hE
  set L := Q.2.2.length with hLdef
  have hL : L = x.basis.length * x.field.deg := hQlen
  -- the equations
  have hkey : ∀ d : Fin L → ℕ,
      decMat (decFp x.field.p) E0.length L (E0.map Prod.fst) *ᵥ (fun b => (d b : ZMod x.field.p)) =
        0 ↔ ∑ b, d b • Q.image x.field.p b = 0 := by
    intro d
    have h1 := eqs_iff L E0 (fun b => (d b : ZMod x.field.p))
    rw [decVec_radEqs_rhs] at h1
    rw [h1, ← decT_nil Q x.field.p]
    exact QO.liftEqs_iff hQfield [] d
  have hker := FpLA.kernel_span (p := x.field.p) E0.length L (E0.map Prod.fst)
  have hwf := FpLA.kernel_wellFormed (p := x.field.p) E0.length L (E0.map Prod.fst)
  -- the combination map
  let Λc : (Fin L → ZMod x.field.p) →ₗ[ZMod x.field.p] E x.n x.field.K :=
    { toFun := fun d => ∑ s, d s • cE x s
      map_add' := fun d d' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c d => by simp [smul_smul, Finset.smul_sum] }
  have hΛc_nat : ∀ d : Fin L → ℕ, Λc (fun b => (d b : ZMod x.field.p)) =
      ∑ s : Fin L, d s • cE x s := fun d => by
    simp only [Λc, LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_smul_eq_nsmul]
  have hcoe : ∀ v ∈ FpLA.kernel x.field.p E0.length L (E0.map Prod.fst),
      decVec (decFp x.field.p) L v =
        fun b : Fin L => (((coeffs v).getD b 0 : ℕ) : ZMod x.field.p) := by
    intro v _
    funext b
    rw [decVec, coeffs, getD_map_eq v _ [] 0 rfl]
    rfl
  have hlift : ∀ v ∈ FpLA.kernel x.field.p E0.length L (E0.map Prod.fst),
      decPair x.field.dec x.n (liftL x.field x.n x.basis (coeffs v)) =
        Λc (decVec (decFp x.field.p) L v) := by
    intro v hv'
    have hlen : (coeffs v).length = L := by simp [coeffs, (hwf v hv').1]
    rw [show decPair x.field.dec x.n (liftL x.field x.n x.basis (coeffs v)) = _ from
      decPair_liftL (x := x) hF hv (coeffs v), hcoe v hv', hΛc_nat]
    exact sum_fin_eq_sum_range hlen (fun s => (coeffs v).getD s 0 • cE x s)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hb
    have hlen : (coeffs v).length = L := by simp [coeffs, (hwf v hv').1]
    have hmem : decPair x.field.dec x.n (liftL x.field x.n x.basis (coeffs v)) = _ :=
      decPair_liftL (x := x) hF hv (coeffs v)
    have hF' : decPair x.field.dec x.n (liftL x.field x.n x.basis (coeffs v)) ∈
        x.F x.field.dec := by
      rw [hmem]
      exact Subalgebra.sum_mem _ fun s _ => nsmul_mem (cE_mem hv _) _
    show _ ∈ x.J x.field.dec
    refine (hπker _ hF').1 ?_
    rw [hmem, pi_sum_cE himg (hlen.trans hL) (fun s => (coeffs v).getD s 0),
      sum_fin_eq_sum_range hlen (fun s => (coeffs v).getD s 0 • Q.image x.field.p s)]
    refine (hkey (fun b => (coeffs v).getD b 0)).1 ?_
    have := (SetLike.ext_iff.1 hker (decVec (decFp x.field.p) L v)).1
      (Submodule.subset_span ⟨v, hv', rfl⟩)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hcoe v hv'] at this
    exact this
  · intro y hy
    have hyF : y ∈ x.F x.field.dec := radF_le_FAlg hy
    have hπy : π y = 0 := (hπker y hyF).2 hy
    obtain ⟨c, hc⟩ := exists_sum_cE (x := x) hF hv hyF
    have hlen : (restrictBasis x.field x.n x.basis).length = L := by
      rw [length_restrictBasis, hL]
    let dN : ℕ → ℕ := fun s =>
      if h : s < (restrictBasis x.field x.n x.basis).length then (c ⟨s, h⟩).val else 0
    let d : Fin L → ℕ := fun b => dN b
    have hyd : y = ∑ s : Fin L, dN s • cE x s := by
      rw [← hc, ← sum_fin_eq_sum_range hlen (fun s => dN s • cE x s)]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [dN, s.isLt, dite_true]
      rw [← Nat.cast_smul_eq_nsmul (ZMod x.field.p), ZMod.natCast_zmod_val]
    have hd0 : ∑ b, d b • Q.image x.field.p b = 0 := by
      rw [← hπy, hyd, pi_sum_cE himg hL dN]
    have hdker : (fun b => (d b : ZMod x.field.p)) ∈
        spanVecs (decFp x.field.p) L (FpLA.kernel x.field.p E0.length L (E0.map Prod.fst)) := by
      rw [hker, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact (hkey d).2 hd0
    have hy' : y ∈ (spanVecs (decFp x.field.p) L
        (FpLA.kernel x.field.p E0.length L (E0.map Prod.fst))).map Λc := by
      refine Submodule.mem_map.2 ⟨_, hdker, ?_⟩
      rw [hΛc_nat, ← hyd]
    rw [spanVecs, Submodule.map_span] at hy'
    have hsub : Submodule.span (ZMod x.field.p) (Λc '' {w | ∃ v ∈ FpLA.kernel x.field.p E0.length L
        (E0.map Prod.fst), decVec (decFp x.field.p) L v = w}) ≤
        (Submodule.span x.field.K {v | ∃ b ∈ radL x.field x.n x.basis Q,
          decPair x.field.dec x.n b = v}).restrictScalars (ZMod x.field.p) := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨v, hv', rfl⟩, rfl⟩
      rw [← hlift v hv']
      have hmem : liftL x.field x.n x.basis (coeffs v) ∈ radL x.field x.n x.basis Q :=
        List.mem_map_of_mem (f := fun c => liftL x.field x.n x.basis (coeffs c)) hv'
      exact Submodule.subset_span ⟨_, hmem, rfl⟩
    exact hsub hy'

/-- **`radL` spans `J`**, for a valid instance and a correct quotient. -/
theorem spanP_radL {x : NormInst} (hx : x.Valid) {Q : AlgInst.QuotOut} (hQ : QuotOK x.toSSQ Q) :
    spanP x (radL x.field x.n x.basis Q) = x.JJ := by
  rw [spanP_eq]
  exact span_radL (x := x.toSSQ) hx.1 hx.2.2.1 hQ

end GroupIso.W7MTC
