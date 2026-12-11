import GroupIso.MTC.Alg.W5.QuadSets

/-!
# The quadratic step of `cor:form-tuples-char2`: correctness

`cor:form-tuples-char2`. Given the complete solution coset `L₀ H` of the augmented matrix tuples,
`mkAT` builds a valid instance of `prop:affine-transporter-flag` (`mkAT_validFq`): the group
`H` acts on the numbered vectors of `F_q^n` (`piHom`, injective), the affine action is `β`
(`linH`, `chH`), and the flag is the flag of partial sums. Its transporter `Trans_{H,β}(0, t)`
corresponds to the solutions `L₀ U` of `x`, and its source stabilizer to `K`
(`quadAlg_spec`).
-/

namespace GroupIso.W5MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.FqLA Matrix

/-- Two homomorphisms with the same values on the listed generators are equal. -/
theorem homOnGens_unique {m : ℕ} {M : Type*} [Monoid M] {gens : List (List ℕ)} {vals : List M}
    {φ ψ : genGroup m gens →* M} (hφ : HomOnGens gens vals φ) (hψ : HomOnGens gens vals ψ) :
    φ = ψ := by
  refine MonoidHom.eq_of_eqOn_dense (s := ((↑) : genGroup m gens → Equiv.Perm (Fin m)) ⁻¹'
    {σ | ∃ l ∈ gens, PermRep m l σ}) (Subgroup.closure_closure_coe_preimage) ?_
  rintro ⟨σ, hσ⟩ ⟨l, hl, hrep⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
  exact (hφ j hj σ hrep).trans (hψ j hj σ hrep).symm

variable {x : FormInst}

theorem numV_eq (hx : x.ValidFq) : numV x = x.field.p ^ (x.n * x.field.deg) := by
  rw [numV, capPow_eq, min_eq_right]
  rw [Nat.mul_comm]
  exact hx.2.2.2

theorem charP_two (hx : x.ValidFq) : CharP x.field.K 2 := by
  have := Fact.mk hx.1.prime
  have := Fact.mk hx.1.irreducible
  rw [← hx.2.1]
  exact charP_of_injective_algebraMap (algebraMap (ZMod x.field.p) x.field.K).injective x.field.p

/-! ### The context: a solution and generators of the augmented automorphism group -/

/-- The data of the quadratic step: a valid instance, the witness `a` decoding to a solution
`L₀` of the augmented tuples, and generators `hs` decoding to `hsGL`, which generate the augmented
automorphism group. -/
structure Ctx (x : FormInst) (a : FMat) (hs : List FMat) where
  hx : x.ValidFq
  L₀ : GL (Fin x.n) x.field.K
  ha : decMat x.field.dec x.n x.n a = L₀
  hL₀ : L₀ ∈ SolAug x
  gs : List (GL (Fin x.n) x.field.K)
  hhs : List.Forall₂ (fun l (U : GL (Fin x.n) x.field.K) => decMat x.field.dec x.n x.n l = U) hs gs
  hgen : ∀ U, U ∈ Subgroup.closure {U | U ∈ gs} ↔ U ∈ AutAug x

namespace Ctx

variable {a : FMat} {hs : List FMat} (C : Ctx x a hs)

/-- The numbering of `F_q^n` by the points of the permutation domain. -/
noncomputable def θ : Fin (numV x) ≃ (Fin x.n → x.field.K) := thetaM C.hx.1 (numV_eq C.hx)

/-- The permutation representation of `GL(n, q)`. -/
noncomputable def π : GL (Fin x.n) x.field.K →* Equiv.Perm (Fin (numV x)) := piHom C.θ

theorem π_injective : Function.Injective C.π := piHom_injective _

/-- The matrix group `H`. -/
noncomputable def Hm : Subgroup (GL (Fin x.n) x.field.K) := Subgroup.closure {U | U ∈ C.gs}

theorem mem_Hm_iff (U : GL (Fin x.n) x.field.K) : U ∈ C.Hm ↔ U ∈ AutAug x := C.hgen U

theorem permRep_gens : List.Forall₂ (fun l U => PermRep (numV x) l (C.π U))
    (hs.map (permL x.field x.n (numV x))) C.gs := by
  rw [List.forall₂_map_left_iff]
  exact C.hhs.imp fun l U h => permRep_permL C.hx.1 (numV_eq C.hx) h

/-- The group of the instance is the image of `H`. -/
theorem H_eq : (mkAT x a hs).H = C.Hm.map C.π := genGroup_eq_map C.permRep_gens

/-- `H → GL(n, q)`, the inverse of `π` on its image. -/
noncomputable def ψ : (mkAT x a hs).H →* C.Hm := preHom C.π_injective C.Hm C.H_eq

theorem π_ψ (h : (mkAT x a hs).H) : C.π (C.ψ h) = h.1 := preHom_spec _ _ _ h

theorem ψ_eq_of {h : (mkAT x a hs).H} {U : GL (Fin x.n) x.field.K}
    (hh : h.1 = C.π U) : (C.ψ h : GL (Fin x.n) x.field.K) = U :=
  C.π_injective ((C.π_ψ h).trans hh)

theorem π_mem {U : GL (Fin x.n) x.field.K} (hU : U ∈ C.Hm) : C.π U ∈ (mkAT x a hs).H := by
  rw [C.H_eq]; exact Subgroup.mem_map_of_mem _ hU

theorem mem_Hm_of_π_mem {U : GL (Fin x.n) x.field.K} (hU : C.π U ∈ (mkAT x a hs).H) :
    U ∈ C.Hm := by
  rw [C.H_eq] at hU; exact (Subgroup.mem_map_iff_mem C.π_injective).1 hU

/-- The linear part `h ↦ U^{(2)} ⊕ ⋯ ⊕ U^{(2)}` for `h = π(U)`. -/
noncomputable def linH : (mkAT x a hs).H →*
    Matrix (Fin (mkAT x a hs).D) (Fin (mkAT x a hs).D) (mkAT x a hs).field.K :=
  haveI := charP_two C.hx
  ((lamHom x.g.length).toMonoidHom.comp (Units.coeHom _)).comp (C.Hm.subtype.comp C.ψ)

theorem linH_apply (h : (mkAT x a hs).H) :
    C.linH h = lam x.g.length ((C.ψ h : GL (Fin x.n) x.field.K) : MK x) := by
  have := charP_two C.hx
  exact lamHom_apply _

/-- The translation part `h ↦ β_U(0)` for `h = π(U)`. -/
noncomputable def chH (h : (mkAT x a hs).H) : Fin (mkAT x a hs).D → (mkAT x a hs).field.K :=
  cvec (Gs x) ((C.ψ h : GL (Fin x.n) x.field.K) : MK x)

/-- The listed generators: `gens[j]` lists `π (gs[j])`. -/
theorem gen_eq {j : ℕ} (hj : j < (mkAT x a hs).gens.length) {σ : Equiv.Perm (Fin (numV x))}
    (hσ : PermRep (numV x) (mkAT x a hs).gens[j] σ) :
    ∃ (hj' : j < C.gs.length), σ = C.π C.gs[j] ∧
      decMat x.field.dec x.n x.n (hs.getD j []) = C.gs[j] := by
  have hlen := C.hhs.length_eq
  have hj1 : j < hs.length := by simpa [mkAT] using hj
  have hj' : j < C.gs.length := hlen ▸ hj1
  refine ⟨hj', ?_, ?_⟩
  · have h := (List.forall₂_iff_get.1 C.permRep_gens).2 j (by simpa using hj1) hj'
    exact hσ.unique (by simpa [mkAT] using h)
  · rw [List.getD_eq_getElem _ _ hj1]
    exact (List.forall₂_iff_get.1 C.hhs).2 j hj1 hj'

theorem linOK : (mkAT x a hs).LinOK x.field.dec C.linH := by
  intro j hj σ hσ
  obtain ⟨hj', hσeq, hdec⟩ := C.gen_eq hj hσ
  have hj1 : j < hs.length := by simpa [mkAT] using hj
  have hval : C.linH ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
      lam x.g.length (C.gs[j] : MK x) := by
    rw [linH_apply, C.ψ_eq_of hσeq]
  refine hval.trans ?_
  show lam x.g.length (C.gs[j] : MK x) = ((hs.map (sqBlkL x.field x.n x.g.length)).map
    (decMat x.field.dec (x.g.length * x.n) (x.g.length * x.n))).getD j 1
  rw [List.getD_eq_getElem _ _ (by simpa using hj1), List.getElem_map, List.getElem_map,
    decMat_sqBlkL C.hx.1, ← List.getD_eq_getElem _ [] hj1, hdec]

theorem linH_unique {L : (mkAT x a hs).H →*
    Matrix (Fin (x.g.length * x.n)) (Fin (x.g.length * x.n)) x.field.K}
    (hL : (mkAT x a hs).LinOK x.field.dec L) : L = C.linH :=
  homOnGens_unique hL C.linOK

theorem ψ_mem_AutAug (h : (mkAT x a hs).H) : (C.ψ h : GL (Fin x.n) x.field.K) ∈ AutAug x :=
  (C.mem_Hm_iff _).1 (C.ψ h).2

theorem cocOK : (mkAT x a hs).CocOK x.field.dec C.linH C.chH := by
  refine ⟨fun g h => ?_, fun j hj σ hσ => ?_⟩
  · rw [linH_apply]
    simp only [chH, map_mul, Subgroup.coe_mul, Units.val_mul]
    refine cvec_mul _ _ _ fun j => ?_
    exact (C.ψ_mem_AutAug h).2 j j.2
  · obtain ⟨hj', hσeq, hdec⟩ := C.gen_eq hj hσ
    have hj1 : j < hs.length := by simpa [mkAT] using hj
    simp only [chH]
    rw [C.ψ_eq_of hσeq]
    show cvec (Gs x) (C.gs[j] : MK x) = decVec x.field.dec (x.g.length * x.n)
      ((hs.map (dvecL x.field x.n x.g x.g)).getD j [])
    rw [List.getD_eq_getElem _ _ (by simpa using hj1), List.getElem_map,
      decVec_dvecL C.hx.1 C.hx.2.1, dvec_self, ← List.getD_eq_getElem _ [] hj1, hdec]

/-! ### Validity of the instance -/

include C in
theorem mkAT_validFq : (mkAT x a hs).ValidFq := by
  obtain ⟨hF, h2, ⟨hAB, hfg, hwf⟩, hb⟩ := C.hx
  have hM := numV_eq C.hx
  refine ⟨hF, ?_⟩
  exact {
    perms := by
      intro l hl
      obtain ⟨l', hl', U, hU⟩ : ∃ l' ∈ hs.map (permL x.field x.n (numV x)), ∃ U, l' = l ∧
          PermRep (numV x) l' (C.π U) := by
        obtain ⟨U, -, h⟩ := forall₂_mem_left C.permRep_gens hl
        exact ⟨l, hl, U, rfl, h⟩
      exact ⟨_, hU.1 ▸ hU.2⟩
    Lmat_len := by simp
    c_len := by simp
    Lmat_wf := by
      intro M hM'
      simp only [List.mem_map] at hM'
      obtain ⟨U, -, rfl⟩ := hM'
      exact wf_sqBlkL hF _ _ _
    vecs_wf := by
      intro w hw
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_flatten,
        List.not_mem_nil, or_false] at hw
      rcases hw with (⟨U, -, rfl⟩ | rfl | rfl) | ⟨l, hl, hwl⟩
      · exact reduced_dvecL hF _ _ _ _
      · exact reduced_zeroV hF _
      · exact reduced_dvecL hF _ _ _ _
      · split_ifs at hl with hn
        · simp only [flagL, List.mem_map, List.mem_range] at hl
          obtain ⟨j, -, rfl⟩ := hl
          simp only [List.mem_map, List.mem_range] at hwl
          obtain ⟨s, -, rfl⟩ := hwl
          exact reduced_eL hF _ _
        · simp at hl
    lin := ⟨C.linH, C.linOK⟩
    coc := fun L hL => ⟨C.chH, by rw [C.linH_unique hL]; exact C.cocOK⟩
    chain := by
      intro j hj
      have hn : 0 < x.n := by
        by_contra hn
        rw [flag_mkAT, ite_eq_right hn] at hj
        exact absurd hj (Nat.not_lt_zero _)
      have hjr : j < x.g.length := by
        rw [flag_mkAT, ite_eq_left hn, flagL, List.length_map, List.length_range] at hj
        exact hj
      rw [Qj_mkAT hF hn a hs hjr.le, Qj_mkAT hF hn a hs hjr]
      refine lt_of_le_of_ne (Zs_mono (Nat.mul_le_mul_right _ (Nat.le_succ j))) fun h => ?_
      have hs' : j * x.n < x.g.length * x.n := Nat.mul_lt_mul_of_pos_right hjr hn
      have := single_mem_Zs (K := x.field.K) hs'
        (show j * x.n < (j + 1) * x.n by rw [Nat.succ_mul]; omega)
      rw [← h] at this
      exact (have := Fact.mk hF.prime; have := Fact.mk hF.irreducible;
        single_not_mem_Zs (K := x.field.K) hs') this
    top := by
      by_cases hn : 0 < x.n
      · have hlen : (mkAT x a hs).flag.length = x.g.length := by
          rw [flag_mkAT, ite_eq_left hn, flagL, List.length_map, List.length_range]
        rw [hlen, Qj_mkAT hF hn a hs le_rfl, Zs_top le_rfl]
      · have h0 : x.n = 0 := by omega
        have hlen : (mkAT x a hs).flag.length = 0 := by rw [flag_mkAT, ite_eq_right hn]; rfl
        rw [hlen]
        refine eq_top_iff.2 fun v _ => ?_
        have : v = 0 := funext fun i => absurd i.2 (by
          show ¬ (i : ℕ) < x.g.length * x.n
          rw [h0, Nat.mul_zero]; exact Nat.not_lt_zero _)
        rw [this]
        exact Submodule.zero_mem _
    invariant := by
      intro L hL h j hj
      rw [C.linH_unique hL]
      by_cases hn : 0 < x.n
      · have hjr : j ≤ x.g.length := by
          rw [flag_mkAT, ite_eq_left hn, flagL, List.length_map, List.length_range] at hj
          exact hj
        rw [Qj_mkAT hF hn a hs hjr]
        rintro _ ⟨v, hv, rfl⟩
        rw [Matrix.toLin'_apply, linH_apply]
        exact lam_mulVec_mem_Zs _ hv
      · have hj0 : j = 0 := by
          rw [flag_mkAT, ite_eq_right hn] at hj; simpa using hj
        subst hj0
        rw [ATInst.Qj, Submodule.map_bot]
    dims := by
      intro j hj
      have := Fact.mk hF.prime
      have := Fact.mk hF.irreducible
      have hn : 0 < x.n := by
        by_contra hn
        rw [flag_mkAT, ite_eq_right hn] at hj
        exact absurd hj (Nat.not_lt_zero _)
      have hjr : j < x.g.length := by
        rw [flag_mkAT, ite_eq_left hn, flagL, List.length_map, List.length_range] at hj
        exact hj
      rw [Qj_mkAT hF hn a hs hjr.le, Qj_mkAT hF hn a hs hjr,
        finrank_Zs (Nat.mul_le_mul_right _ hjr.le), finrank_Zs (Nat.mul_le_mul_right _ hjr)]
      show (j + 1) * x.n ≤ j * x.n + x.n
      rw [Nat.succ_mul]
    budget := hb }

/-! ### The transporter -/

theorem decVec_v : decVec x.field.dec (mkAT x a hs).D (mkAT x a hs).v =
    dvec (Fs x) (Gs x) ((C.L₀⁻¹ : GL (Fin x.n) x.field.K) : MK x) := by
  show decVec x.field.dec (x.g.length * x.n) (dvecL x.field x.n x.f x.g (invMat x.field x.n a)) = _
  rw [decVec_dvecL C.hx.1 C.hx.2.1]
  congr 1
  exact decMat_invMat C.hx.1 _ _ (by rw [C.ha]; exact coe_mul_inv C.L₀)

include C in
theorem decVec_u : decVec x.field.dec (mkAT x a hs).D (mkAT x a hs).u = 0 :=
  decVec_zeroV C.hx.1 _

theorem ψ_π' {U : GL (Fin x.n) x.field.K} (hU : C.π U ∈ (mkAT x a hs).H) :
    (C.ψ ⟨C.π U, hU⟩ : GL (Fin x.n) x.field.K) = U := C.ψ_eq_of rfl

/-- `π(U) ∈ Trans_{H,β}(0, t)` exactly when `β_U(0) = t`. -/
theorem mem_Trans {U : GL (Fin x.n) x.field.K} (hU : U ∈ C.Hm) :
    C.π U ∈ (mkAT x a hs).Trans x.field.dec C.linH C.chH ↔
      cvec (Gs x) (U : MK x) = dvec (Fs x) (Gs x) ((C.L₀⁻¹ : GL (Fin x.n) x.field.K) : MK x) := by
  constructor
  · rintro ⟨h, hh, heq⟩
    rw [C.decVec_u, mulVec_zero, zero_add, decVec_v] at heq
    have e := C.ψ_eq_of hh
    simp only [chH, e] at heq
    exact heq
  · intro h
    refine ⟨⟨C.π U, C.π_mem hU⟩, rfl, ?_⟩
    rw [C.decVec_u, mulVec_zero, zero_add, decVec_v]
    simp only [chH, C.ψ_π']
    exact h

theorem exists_us {ls : List (List ℕ)} {gs' : List (Equiv.Perm (Fin (numV x)))}
    (h : List.Forall₂ (PermRep (numV x)) ls gs') (hH : ∀ g ∈ gs', g ∈ (mkAT x a hs).H) :
    ∃ us : List (GL (Fin x.n) x.field.K),
      List.Forall₂ (fun l U => PermRep (numV x) l (C.π U)) ls us ∧ (∀ U ∈ us, U ∈ C.Hm) ∧
        gs' = us.map C.π := by
  induction h with
  | nil => exact ⟨[], List.Forall₂.nil, by simp, rfl⟩
  | @cons l g ls gs' hlg _ ih =>
    obtain ⟨us, h1, h2, h3⟩ := ih fun g' hg' => hH g' (List.mem_cons_of_mem _ hg')
    have hg := hH g List.mem_cons_self
    rw [C.H_eq] at hg
    obtain ⟨U, hU, rfl⟩ := Subgroup.mem_map.1 hg
    refine ⟨U :: us, List.Forall₂.cons hlg h1, ?_, by rw [h3]; rfl⟩
    intro V hV
    rcases List.mem_cons.1 hV with rfl | hV
    · exact hU
    · exact h2 V hV

include C in
theorem lam_inv_mul (b : GL (Fin x.n) x.field.K) :
    lam x.g.length ((b⁻¹ : GL (Fin x.n) x.field.K) : MK x) * lam x.g.length (b : MK x) = 1 := by
  have := charP_two C.hx
  rw [← lamHom_apply, ← lamHom_apply, ← map_mul, coe_inv_mul, map_one]

end Ctx

/-- **Correctness of the quadratic step** (`cor:form-tuples-char2`): from the complete solution coset
of the augmented matrix tuples, `quadAlg` returns the complete solution set of `x`, for any
correct point affine transporter algorithm. -/
theorem quadAlg_spec {atA : ATInst → TransOut} (hat : ∀ I : ATInst, I.ValidFq → I.SpecFq (atA I))
    (hx : x.ValidFq) {c : MatCosetOut} (hc : AugSpec x c) : x.SpecFq (quadAlg atA (x, c)) := by
  have hfg : x.f.length = x.g.length := hx.2.2.1.2.1
  rcases c with _ | ⟨a, hs⟩
  · intro L hL
    exact hc L (mem_SolAug_of_mem_SolSet hfg hL)
  obtain ⟨L₀, ha, hL₀, gs, hhs, hgen⟩ := hc
  let C : Ctx x a hs := ⟨hx, L₀, ha, hL₀, gs, hhs, hgen⟩
  have hspec := hat _ C.mkAT_validFq C.linH C.linOK C.chH C.cocOK
  show x.SpecFq ((atA (mkAT x a hs)).elim none fun wg => some (quadOut x a wg))
  rcases hout : atA (mkAT x a hs) with _ | ⟨w, ws⟩
  · rw [hout] at hspec
    intro L hL
    have hU := inv_mul_mem_AutAug hL₀ (mem_SolAug_of_mem_SolSet hfg hL)
    have hUm : L₀⁻¹ * L ∈ C.Hm := (C.mem_Hm_iff _).2 hU
    refine hspec (C.π (L₀⁻¹ * L)) (C.π_mem hUm) ?_
    rw [C.mem_Trans hUm]
    exact (mul_mem_SolSet_iff hfg hL₀ hU).1 (by rw [mul_inv_cancel_left]; exact hL)
  rw [hout] at hspec
  obtain ⟨w', hw', hw'H, hw'T, gs', hgs', hgs'H, hcl⟩ := hspec
  have hw'H' := hw'H
  rw [C.H_eq] at hw'H'
  obtain ⟨b, hbH, rfl⟩ := Subgroup.mem_map.1 hw'H'
  have hbA := (C.mem_Hm_iff b).1 hbH
  have hbT := (C.mem_Trans hbH).1 hw'T
  have hM := numV_eq hx
  obtain ⟨us, hus, husH, rfl⟩ := C.exists_us hgs' hgs'H
  refine ⟨L₀ * b, ?_, (mul_mem_SolSet_iff hfg hL₀ hbA).2 hbT, us, ?_, fun U => ?_⟩
  · show decMat x.field.dec x.n x.n (matMul x.field x.n a (matOfPermL x.field x.n (numV x) w)) = _
    rw [decMat_matMul hx.1, ha, decMat_matOfPermL hx.1 hM hw', Units.val_mul]
  · show List.Forall₂ _ (ws.map (matOfPermL x.field x.n (numV x))) us
    rw [List.forall₂_map_left_iff]
    exact hus.imp fun l U h => decMat_matOfPermL hx.1 hM h
  rw [mem_AutSet_iff_cvec hfg]
  have h1 : U ∈ Subgroup.closure {U | U ∈ us} ↔
      C.π U ∈ Subgroup.closure {g | g ∈ us.map C.π} := by
    rw [show {g | g ∈ us.map C.π} = C.π '' {U | U ∈ us} by ext; simp, ← MonoidHom.map_closure,
      Subgroup.mem_map_iff_mem C.π_injective]
  rw [h1, hcl]
  constructor
  · rintro ⟨hUH, hT⟩
    have hUm := C.mem_Hm_of_π_mem hUH
    rw [← map_mul, C.mem_Trans (C.Hm.mul_mem hbH hUm), Units.val_mul,
      cvec_mul (Gs x) _ _ fun j => ((C.mem_Hm_iff U).1 hUm).2 j j.2, hbT, add_eq_left] at hT
    refine ⟨(C.mem_Hm_iff U).1 hUm, ?_⟩
    have := congrArg (fun v => lam x.g.length ((b⁻¹ : GL (Fin x.n) x.field.K) : MK x) *ᵥ v) hT
    simp only [mulVec_mulVec, C.lam_inv_mul, one_mulVec, mulVec_zero] at this
    exact this
  · rintro ⟨hUA, hc0⟩
    have hUm := (C.mem_Hm_iff U).2 hUA
    refine ⟨C.π_mem hUm, ?_⟩
    rw [← map_mul, C.mem_Trans (C.Hm.mul_mem hbH hUm), Units.val_mul,
      cvec_mul (Gs x) _ _ fun j => hUA.2 j j.2, hc0, mulVec_zero, add_zero]
    exact hbT

end GroupIso.W5MTC
