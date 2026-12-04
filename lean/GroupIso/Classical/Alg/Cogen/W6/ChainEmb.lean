import GroupIso.Classical.Alg.Cogen.W6.ChainDen

/-!
# The chain injectives embed in the universal model

The proof of `W5Cogen.univEmb_chain` (`family:representation-reduction`, with the chain injectives
`M_i/K_i I` and `(⊕_i M_i)/P_*` of `family:chain-injectives`), namespace
`GroupIso.W6Cogen`.

For a classical witness and a factor `i`, the natural coordinates `e_i : F_p^{d_i} ≅ K_i^{n_i}`
of `W4Cogen.witness_key` give `ψ_i(Y) = e_i⁻¹ (λ_i Y) e_i` (`exists_chainMap`), an additive map
`Mat(n_i, K_i) → Mat(d_i, F_p)` into the commutant of `θ_i`, equivariant for conjugation, sending
the scalars of `K_i` onto the span of the powers of `θ_i` and only the scalars there; the scalar
`λ_i ≠ 0` (nondegeneracy of the trace form) makes `(ψ_i(c I))_{00} = trDef(c)`.

* `e = some k` (factor `i`): `y ↦ ψ_i(y_k)` placed in the chain component `i`. The denominator
  there is the span of the powers of `θ_i`, the image of `K_i I`.
* `e = none`: `y ↦ Σ_k ψ_{i_k}(y_k)` placed in the chain components `t + i_k`. The denominator
  there is `{(X_i)_i : X_i ∈ F_p[θ_i], Σ_i (X_i)_{00} = 0}`, which meets the image of `⊕_k M_k`
  exactly in the image of `P_*` (`Σ_k trDef(c_k) = 0`).

* `univEmb_chain_proof`: the statement of `W5Cogen.univEmb_chain`, proved.
-/

namespace GroupIso.W6Cogen

open Matrix GroupIso.Classical GroupIso.Classical.W5Cogen GroupIso.Classical.W4OddR
  GroupIso.MatrixGroup.W3Coords GroupIso.W4Cogen GroupIso.GroupIsoSec.CohomAlg2

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The properties of a map `ψ : Mat(n_i, K_i) → Mat(d_i, F_p)` that places the chain injectives in
the chain components of the factor `i`. -/
structure ChainMapOK {Fs : Fin I.t → ClFactor I.p} (Φ : ClProd Fs →* I.grp) (i : Fin I.t)
    (ψ : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K →+
      Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) : Prop where
  theta : ∀ Y, decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) * ψ Y =
    ψ Y * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i)
  conj : ∀ (g : ClProd Fs) Y, ψ (conjRep (Fs i).form (g i) Y) =
    ((I.natGL i (Φ g) : GL _ _) : Matrix _ _ (ZMod I.p)) * ψ Y *
      ((I.natGL i (Φ g)⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p))
  scal : ∀ c : (Fs i).K, ψ (Matrix.scalar _ c) ∈ thSpan I i
  scal_inv : ∀ Y, ψ Y ∈ thSpan I i → ∃ c : (Fs i).K, Y = Matrix.scalar _ c
  npos : 0 < (Fs i).n
  dpos : 0 < I.d i

/-- **The placing map of a factor** (odd characteristic): `ψ(Y) = e⁻¹ (λ Y) e` in the natural
coordinates `e` of a classical witness, with `λ ≠ 0` chosen so that `(ψ(c I))_{00} = trDef(c)`. -/
theorem exists_chainMap (hI : I.Valid) (hp : I.p ≠ 2) {Fs : Fin I.t → ClFactor I.p}
    {Φ : ClProd Fs →* I.grp} (hw : I.ClassicalWitness Fs Φ) (i : Fin I.t) :
    ∃ ψ, ChainMapOK I Φ i ψ ∧ ∀ c : (Fs i).K, e00 (ψ (Matrix.scalar _ c)) = trDef (Fs i) c := by
  let _ := ZMod.algebra (Fs i).K I.p
  obtain ⟨e, hint, hd, hn, ⟨ℓ, hθ⟩, hsc, hinv⟩ := factor_data I hI hw i
  obtain ⟨μ, hμ0, hμ⟩ := exists_trace_rep e hd
  have hlam : μ⁻¹ * hfac (Fs i) ≠ 0 := mul_ne_zero (inv_ne_zero hμ0) (hfac_ne_zero hp _)
  have hsc1 : ∀ c : (Fs i).K, (μ⁻¹ * hfac (Fs i)) • Matrix.scalar (Fin (Fs i).n) c =
      (μ⁻¹ * hfac (Fs i) * c) • (1 : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) := fun c => by
    rw [← P6bC2Adj.smul_one_eq_scalar, smul_smul]
  let ψ : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K →+
      Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p) :=
    { toFun := fun Y => cM e ((μ⁻¹ * hfac (Fs i)) • Y)
      map_zero' := by rw [smul_zero, cM_zero]
      map_add' := fun Y Z => by rw [smul_add, cM_add] }
  have hψ : ∀ Y, ψ Y = cM e ((μ⁻¹ * hfac (Fs i)) • Y) := fun _ => rfl
  refine ⟨ψ, ⟨fun Y => ?_, fun g Y => ?_, fun c => ?_, fun Y hY => ?_, hn, hd⟩, fun c => ?_⟩
  · rw [hψ, hθ]; exact cM_comm_scalM e _ ℓ
  · have hB : ∀ y, e (((I.natGL i (Φ g)⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ y) =
        (((g i : GL (Fin (Fs i).n) (Fs i).K)⁻¹ : GL (Fin (Fs i).n) (Fs i).K) :
          Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ e y := fun y => by
      rw [← map_inv]; exact hint g⁻¹ y
    have := cM_conj e (hint g) hB ((μ⁻¹ * hfac (Fs i)) • Y)
    rw [Matrix.mul_smul, Matrix.smul_mul] at this
    rw [hψ, hψ, P6bOddImg.conjRep_apply']
    exact this
  · rw [hψ, hsc1, cM_smul_one]; exact hsc _
  · obtain ⟨a, ha⟩ := hinv _ hY
    rw [hψ, ← cM_smul_one] at ha
    have h2 := cM_injective e ha
    refine ⟨(μ⁻¹ * hfac (Fs i))⁻¹ * a, ?_⟩
    rw [← P6bC2Adj.smul_one_eq_scalar, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  · rw [hψ, hsc1, cM_smul_one, e00_of_pos hd, hμ, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hμ0,
      one_mul, trDef_eq]
    rfl

/-- **The chain injectives embed in the universal model**: the statement of
`W5Cogen.univEmb_chain` (`family:representation-reduction`, `family:chain-injectives`). -/
theorem univEmb_chain_proof (hI : I.Valid) (hp : I.p ≠ 2) :
    ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ e : Option (Fin (W4OddR.divSet Fs).card),
        ∃ h : P6bC2Adj.JW (W4OddR.subFam Fs (W4OddR.divIdx Fs)) →+
            (Fin (univOut I).modI.dim → ZMod I.p),
          (∀ y, h y ∈ I.numOf (univOut I).modI) ∧
          (∀ y ∈ W4OddR.chainP Fs (W4OddR.divIdx Fs) e, h y ∈ I.denOf (univOut I).modI) ∧
          (∀ j < I.gens.length, ∀ g, IsGen I Φ j g → ∀ y,
            h (W4OddR.chainRep Fs (W4OddR.divIdx Fs) g y) -
              decMat (decFp I.p) (univOut I).modI.dim (univOut I).modI.dim
                ((univOut I).modI.act.getD j []) *ᵥ h y ∈ I.denOf (univOut I).modI) ∧
          ∀ y ∈ W4OddR.chainN Fs (W4OddR.divIdx Fs) e, h y ∈ I.denOf (univOut I).modI →
            y ∈ W4OddR.chainP Fs (W4OddR.divIdx Fs) e := by
  intro Fs Φ hw e
  choose ψ hψ htr using fun i => exists_chainMap I hI hp hw i
  have hpos : ∀ i < I.t, 0 < I.d i := fun i hi => (hψ ⟨i, hi⟩).dpos
  have key : ∀ N (hN : N = shapeDim I.d (extZ I)),
      ∃ h : P6bC2Adj.JW (W4OddR.subFam Fs (W4OddR.divIdx Fs)) →+ (Fin N → ZMod I.p),
        (∀ y, h y ∈ (spanVecs (decFp I.p) N
          (numVecsL I.p I.dims I.gens (shapeT I.shape) I.budget)).toAddSubgroup) ∧
        (∀ y ∈ W4OddR.chainP Fs (W4OddR.divIdx Fs) e, h y ∈ (spanVecs (decFp I.p) N
          (denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget)).toAddSubgroup) ∧
        (∀ j < I.gens.length, ∀ g, IsGen I Φ j g → ∀ y,
          h (W4OddR.chainRep Fs (W4OddR.divIdx Fs) g y) - decMat (decFp I.p) N N
            ((Alg.genMatsL I.p N I.dims I.gens (extShape I.dims.length (shapeT I.shape))).getD j [])
              *ᵥ h y ∈ (spanVecs (decFp I.p) N
                (denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget)).toAddSubgroup) ∧
        ∀ y ∈ W4OddR.chainN Fs (W4OddR.divIdx Fs) e, h y ∈ (spanVecs (decFp I.p) N
          (denVecsL I.p I.dims I.gens (shapeT I.shape) I.budget)).toAddSubgroup →
            y ∈ W4OddR.chainP Fs (W4OddR.divIdx Fs) e := by
    rintro N rfl
    cases e with
    | some k =>
      have hm : (divIdx Fs k : ℕ) < 2 * I.t := by have := (divIdx Fs k).2; omega
      have hmod : (divIdx Fs k : ℕ) % I.t = divIdx Fs k := Nat.mod_eq_of_lt (divIdx Fs k).2
      refine ⟨(placedXHom I hm (divIdx Fs k)).comp ((ψ (divIdx Fs k)).comp
        (Pi.evalAddMonoidHom (fun k => Matrix (Fin (Fs (divIdx Fs k)).n) (Fin (Fs (divIdx Fs k)).n)
          (Fs (divIdx Fs k)).K) k)), fun y => ?_, fun y hy => ?_, fun j hj g hg y => ?_,
        fun y hy hden => ?_⟩
      · exact placedX_mem I hI hm hmod _ ((hψ _).theta _)
      · obtain ⟨h1, -⟩ := (P6bC2Adj.mem_atIdx _).1 hy
        obtain ⟨c, hc⟩ := (AddSubgroup.mem_inf.1 h1).2
        change placedX I hm (divIdx Fs k) (ψ (divIdx Fs k) (y k)) ∈ univPI I
        rw [← hc]
        exact den1_mem I hI (divIdx Fs k).2 ((hψ _).scal c)
      · change placedX I hm (divIdx Fs k) (ψ (divIdx Fs k) (chainRep Fs (divIdx Fs) g y k)) -
          _ *ᵥ placedX I hm (divIdx Fs k) (ψ (divIdx Fs k) (y k)) ∈ univPI I
        rw [act_eq I hI hj hg, placedX_equiv I hm hmod, chainRep_apply, (hψ _).conj, sub_self]
        exact zero_mem _
      · obtain ⟨h1, h2⟩ := (P6bC2Adj.mem_atIdx _).1 hy
        have hX := mem_of_chBlk I hm hmod ((univPI_le_chainGood I hI hpos hden).1 _ hm)
        obtain ⟨c, hc⟩ := (hψ _).scal_inv _ hX
        exact (P6bC2Adj.mem_atIdx _).2 ⟨AddSubgroup.mem_inf.2 ⟨h1, ⟨c, hc.symm⟩⟩, h2⟩
    | none =>
      have hm : ∀ k, I.t + (divIdx Fs k : ℕ) < 2 * I.t := fun k => by
        have := (divIdx Fs k).2; omega
      have hmod : ∀ k, (I.t + (divIdx Fs k : ℕ)) % I.t = divIdx Fs k := fun k => by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (divIdx Fs k).2]
      refine ⟨∑ k, (placedXHom I (hm k) (divIdx Fs k)).comp ((ψ (divIdx Fs k)).comp
        (Pi.evalAddMonoidHom (fun k => Matrix (Fin (Fs (divIdx Fs k)).n) (Fin (Fs (divIdx Fs k)).n)
          (Fs (divIdx Fs k)).K) k)), fun y => ?_, fun y hy => ?_, fun j hj g hg y => ?_,
        fun y hy hden => ?_⟩
      · rw [AddMonoidHom.finsetSum_apply]
        exact AddSubgroup.sum_mem _ fun k _ => placedX_mem I hI (hm k) (hmod k) _ ((hψ _).theta _)
      · obtain ⟨c, -, hs, rfl⟩ := P6bC2Adj.exists_of_mem_traceDen _ hy
        rw [AddMonoidHom.finsetSum_apply]
        change ∑ k, placedX I (hm k) (divIdx Fs k) (ψ (divIdx Fs k) (c k • 1)) ∈ univPI I
        refine den_trace_mem I hI hpos (divIdx Fs) (fun k => ψ (divIdx Fs k) (c k • 1))
          (fun k => by rw [P6bC2Adj.smul_one_eq_scalar]; exact (hψ _).scal _) ?_
        simp only [P6bC2Adj.smul_one_eq_scalar, htr]
        exact hs
      · rw [AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply, act_eq I hI hj hg,
          Matrix.mulVec_sum, ← Finset.sum_sub_distrib]
        refine AddSubgroup.sum_mem _ fun k _ => ?_
        change placedX I (hm k) (divIdx Fs k) (ψ (divIdx Fs k) (chainRep Fs (divIdx Fs) g y k)) -
          rhoExt I (Φ g) *ᵥ placedX I (hm k) (divIdx Fs k) (ψ (divIdx Fs k) (y k)) ∈ univPI I
        rw [placedX_equiv I (hm k) (hmod k), chainRep_apply, (hψ _).conj, sub_self]
        exact zero_mem _
      · have hy' : ∀ k, y k ∈ adjM (Fs (divIdx Fs k)).form := fun k => hy k trivial
        have hG := univPI_le_chainGood I hI hpos hden
        have hblk : ∀ k, ψ (divIdx Fs k) (y k) ∈ thSpan I (divIdx Fs k) := by
          intro k
          have h1 := hG.1 _ (hm k)
          rw [AddMonoidHom.finsetSum_apply, map_sum, Finset.sum_eq_single k] at h1
          · exact mem_of_chBlk I (hm k) (hmod k) h1
          · intro k' _ hk'
            exact chBlk_placedX_ne I (hm k) (hm k') (fun h => hk'
              (divIdx_injective Fs (Fin.ext (by omega)))) _ _
          · simp
        choose c hc using fun k => (hψ _).scal_inv _ (hblk k)
        have hcd : ∀ k, c k ∈ defField (Fs (divIdx Fs k)).form := fun k =>
          P6bOddImg.mem_defField_of_scalar _ (hw.1 _).1 (hψ _).npos (hc k ▸ hy' k)
        have htr0 : ∑ k, trDef (Fs (divIdx Fs k)) (c k) = 0 := by
          have h2 := hG.2
          rw [AddMonoidHom.finsetSum_apply, map_sum] at h2
          rw [← h2]
          refine Finset.sum_congr rfl fun k _ => ?_
          change _ = tr00 I (placedX I (hm k) _ (ψ (divIdx Fs k) (y k)))
          rw [tr00_placedX I (hm k) (hmod k), ite_eq_left (by omega), hc k, htr]
        have hy2 : y = fun k => c k • (1 : Matrix (Fin (Fs (divIdx Fs k)).n)
            (Fin (Fs (divIdx Fs k)).n) (Fs (divIdx Fs k)).K) :=
          funext fun k => by rw [hc k, P6bC2Adj.smul_one_eq_scalar]
        rw [hy2]
        exact P6bC2Adj.smul_one_mem_traceDen _ c hcd htr0
  exact key _ (dimIL_eq I hI)

end GroupIso.W6Cogen
