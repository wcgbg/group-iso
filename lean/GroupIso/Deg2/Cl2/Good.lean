import GroupIso.Deg2.Cl2.Witness
import GroupIso.Deg2.Cl2.Perfect

/-!
# The setup promises of the classical solver

The proof of `Cl.cl_good` (`app:classical-transporter`, `transport:two-reductions-before-solving-matrices`): for a valid instance of
`prop:deg2-classical` in which distinct argument spaces belong to distinct factors,

* `rr_valid`: the instance `toRR` of `family:representation-reduction` is valid; its classical
  promise is `classical_witness` (`Cl2/Witness.lean`);
* `good_ker`: the cocycle vanishes modulo `P` on the kernel of `κ : H → D`. That kernel is the
  image of the product `U` of the unused factors; on `U` the action is trivial, so `h ↦ c_h + P`
  is a homomorphism to `N/P`, and `U` is perfect (`group_perfect`).
-/

namespace GroupIso.Deg2.Cl2

open GroupIso.Classical Matrix GroupIso.Deg2.Cl

/-- Over `F_p` presented by `X`, the degree is one. -/
theorem deg_one {J : QTMTInst} (h : J.ValidFp 2) : J.field.deg = 1 := by
  rw [h.2.1]
  rfl

variable (I : ClassicalQTMTInst)

/-- **The instance of `family:representation-reduction` is valid.** -/
theorem rr_valid (hI : I.Valid) (hd : (I.factorOf.map Prod.fst).Nodup) :
    (toRR I.qtmt).Valid := by
  have hV := hI.qtmt.2.2
  have h1 := deg_one hI.qtmt
  obtain ⟨ρ, hρ⟩ := hV.rep
  refine ⟨hI.qtmt.1, fun r hr => ?_, classical_witness I hI hd, hV.factors, hV.degree,
    fun v hv => ?_, fun x hx => hV.P_le_N hx, fun {_} => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨hl, hw⟩ := hV.reps_wf r hr
    refine ⟨hl, fun i hi => ⟨by rw [← h1]; exact hw i hi, ?_⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hjg : j < I.qtmt.gens.length := by rw [← hV.reps_len]; exact hj
    obtain ⟨σ, hσ⟩ := hV.perms _ (List.getElem_mem hjg)
    have e := hρ i hi j hjg σ hσ
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map] at e
    rw [← Matrix.isUnit_iff_isUnit_det]
    change IsUnit (decMat (decFp I.qtmt.field.p) (I.qtmt.d i) (I.qtmt.d i)
      ((I.qtmt.reps[j]).getD i []))
    rw [← e]
    exact (Group.isUnit _).map (ρ i)
  · have := hV.vecs_wf v (by simp only [List.mem_append] at hv ⊢; tauto)
    rwa [h1] at this
  · intro g x hx
    obtain ⟨h, rfl⟩ := kap_surj hρ hV g
    have hm := (hV.invariant ρ hρ h).1 ⟨x, hx, rfl⟩
    have e : (toRR I.qtmt).repM (kap I.qtmt hρ h) x = I.qtmt.L ρ h *ᵥ x := repM_kap' hρ h x
    rw [e]
    exact hm
  · intro g x hx
    obtain ⟨h, rfl⟩ := kap_surj hρ hV g
    have hm := (hV.invariant ρ hρ h).2 ⟨x, hx, rfl⟩
    have e : (toRR I.qtmt).repM (kap I.qtmt hρ h) x = I.qtmt.L ρ h *ᵥ x := repM_kap' hρ h x
    rw [e]
    exact hm
  · have := hV.budget
    rwa [h1, one_mul] at this

/-- The action on `Z` of an element acting trivially on every argument space is trivial. -/
theorem L_eq_one [Fact I.qtmt.field.p.Prime] {ρ : Reps I.qtmt} {h : I.qtmt.H}
    (hh : ∀ i < I.qtmt.dims.length, ρ i h = 1) : I.qtmt.L ρ h = 1 := by
  unfold QTMTInst.L
  have e : (fun i => ρ i h) = fun i => (1 : Matrix (Fin (I.qtmt.d i)) (Fin (I.qtmt.d i))
      (ZMod I.qtmt.field.p)) := by
    funext i
    by_cases hi : i < I.qtmt.dims.length
    · exact hh i hi
    · have h0 : I.qtmt.d i = 0 := List.getD_eq_default _ _ (by omega)
      ext a
      exact (Fin.cast h0 a).elim0
  rw [e]
  exact shapeMat_one _

/-- **The cocycle vanishes modulo `P` on the kernel of `κ`** (`transport:two-reductions-before-solving-matrices`, `app:classical-transporter`):
that kernel is the image of the unused factors, which are perfect. -/
theorem good_ker (hI : I.Valid) (ρ : Reps I.qtmt) (hρ : I.qtmt.RepOK (decFp I.qtmt.field.p) ρ) (ch : I.qtmt.H → _)
    (hch : I.qtmt.CocycleOK (decFp I.qtmt.field.p) ρ ch) (h : I.qtmt.H)
    (hh : ∀ i < I.qtmt.dims.length, ρ i h = 1) : ch h ∈ I.qtmt.Psp (decFp I.qtmt.field.p) := by
  classical
  have : Fact I.qtmt.field.p.Prime := ⟨hI.qtmt.1⟩
  obtain ⟨π, hπs, -, -, hact⟩ := hI.cover
  obtain ⟨ψ, hψ⟩ := act_rel I hI hact hρ
  -- `R(x) = 1` exactly when `π(x)` acts trivially on the argument spaces
  have hR1 : ∀ x, rOf I hI x = 1 → ∀ i < I.qtmt.dims.length, ρ i (π x) = 1 := by
    intro x hx i hi
    refine matrix_eq_of_mulVec fun w => ?_
    obtain ⟨v, rfl⟩ := (ψ ⟨i, hi⟩).surjective w
    have := hψ x ⟨i, hi⟩ v
    rw [hx] at this
    simpa [ClProd.nat] using this
  have hR2 : ∀ x, (∀ i < I.qtmt.dims.length, ρ i (π x) = 1) → rOf I hI x = 1 := by
    intro x hx
    funext i
    apply Subtype.ext
    apply Units.ext
    refine matrix_eq_of_mulVec fun v => (ψ i).injective ?_
    have := hψ x i v
    rw [hx i i.2, Matrix.one_mulVec] at this
    simpa [ClProd.nat] using this.symm
  -- the subgroup `U` of the unused factors
  let H : ∀ k : I.cp.ι, Subgroup ↥(I.cp.factors[k]).group := fun k =>
    if k ∈ Set.range (jOf I hI) then ⊥ else ⊤
  let U : Subgroup I.cp.Cover := Subgroup.pi Set.univ H
  have hθ1 : ∀ (F : ClassicalFactor) (δ : Bool) (g : GL (Fin F.n) F.K),
      thetaOf F δ g = 1 ↔ g = 1 := by
    intro F δ g
    refine ⟨fun hg => ?_, fun hg => by rw [hg, map_one]⟩
    unfold thetaOf at hg
    split_ifs at hg
    · rw [← dualHomR_dualHomR g, hg, map_one]
    · exact hg
  have hU : ∀ u ∈ U, rOf I hI u = 1 := by
    intro u hu
    funext i
    apply Subtype.ext
    rw [rOf_apply]
    have hk : u (jOf I hI i) ∈ H (jOf I hI i) := hu _ (Set.mem_univ _)
    simp only [H, Set.mem_range_self, ↓reduceIte, Subgroup.mem_bot] at hk
    rw [hk]
    exact map_one _
  have hUU : ⁅U, U⁆ = U := by
    simp only [U]
    rw [Subgroup.commutator_pi_pi_of_finite]
    congr 1
    funext k
    simp only [H]
    split_ifs
    · exact Subgroup.commutator_bot_left _
    · exact group_perfect (factor_valid I hI k).1 (factor_stable I hI k)
  -- on `U`, `u ↦ c_{π u} + P` is a homomorphism
  have hL : ∀ u ∈ U, I.qtmt.L ρ (π u) = 1 := fun u hu => L_eq_one I (hR1 u (hU u hu))
  have hc1 : ch 1 ∈ I.qtmt.Psp (decFp I.qtmt.field.p) := by
    have := hch.2.1 1 1
    rw [mul_one, show I.qtmt.L ρ 1 = 1 from L_eq_one I fun i _ => map_one _,
      Matrix.one_mulVec] at this
    have e : ch 1 - (ch 1 + ch 1) = -ch 1 := by abel
    rw [e] at this
    exact (Submodule.neg_mem_iff _).1 this
  let φ : ↥U →* Multiplicative ((Fin I.qtmt.D → ZMod I.qtmt.field.p) ⧸
      I.qtmt.Psp (decFp I.qtmt.field.p)) :=
    { toFun := fun u => Multiplicative.ofAdd (Submodule.Quotient.mk (ch (π u)))
      map_one' := by
        rw [OneMemClass.coe_one, map_one, ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]
        exact hc1
      map_mul' := fun u v => by
        rw [← ofAdd_add, ← Submodule.Quotient.mk_add, Subgroup.coe_mul, map_mul]
        congr 1
        apply (Submodule.Quotient.eq _).2
        have := hch.2.1 (π u) (π v)
        rwa [hL u u.2, Matrix.one_mulVec] at this }
  obtain ⟨x0, rfl⟩ := hπs h
  have hx0 : x0 ∈ U := by
    have hR := hR2 x0 hh
    rw [Subgroup.mem_pi]
    intro k _
    simp only [H]
    split_ifs with hk
    · obtain ⟨i, rfl⟩ := hk
      have := congrArg (fun y => (y i).1) hR
      simp only [rOf_apply] at this
      rw [Subgroup.mem_bot]
      exact Subtype.ext ((hθ1 _ _ _).1 this)
    · exact Subgroup.mem_top _
  rw [← hUU, show U = U.subtype.range from U.range_subtype.symm, MonoidHom.range_eq_map,
    ← Subgroup.map_commutator] at hx0
  obtain ⟨y, hy, rfl⟩ := hx0
  have := Group.Abelianization.commutator_le_ker φ hy
  rw [MonoidHom.mem_ker] at this
  change Multiplicative.ofAdd (Submodule.Quotient.mk (ch (π y))) = 1 at this
  rwa [ofAdd_eq_one, Submodule.Quotient.mk_eq_zero] at this

/-- **The setup promises** (`app:classical-transporter`, `transport:two-reductions-before-solving-matrices`). -/
theorem good_of_valid (hI : I.Valid) (hd : (I.factorOf.map Prod.fst).Nodup) : Good I.qtmt :=
  ⟨hI.qtmt, rr_valid I hI hd, fun ρ hρ ch hch h hh => good_ker I hI ρ hρ ch hch h hh⟩

end GroupIso.Deg2.Cl2
