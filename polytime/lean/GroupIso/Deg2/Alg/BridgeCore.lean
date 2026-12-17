import GroupIso.Deg2.R4b.Quasisimple

/-!
# The normal classical core of a prepared call exists

`transport:joint-core` (restated and proved `transport:r4-joint-classical-subgroup`), `rewrite:step-local` (step
R4(a): "Lemma `transport:joint-core` gives a normal classical subgroup `D ⊴ J`"). The mathematical
content of the sub-step `W3Bridge.normal_core`: for a prepared call with `b ≤ b₀`, the full
preimage `S = θ⁻¹(D × 1)` of the classical product `D ⊴ A` of `Prepared` is a classical core of
index at most `b₀! · p^{(c + c_stab b₀) d}` (as in `R4.prepared_core_exists`), it is normal in
`H` (as `D ⊴ A`), and it contains every element acting trivially on all factor modules. Only the
computation of generators of such a subgroup is the content of the sub-step.

The argument is that of `R4.prepared_joint_core` and `R4.prepared_core_exists`, with the subgroup
made explicit; the quasisimplicity of the stable classical factors is
`R4b.classicalFactor_quasisimple` (`Cited.kleidmanLiebeck90_classical_quasisimple`).
-/

namespace GroupIso.Deg2.W3Bridge

open GroupIso.Deg2.Alg GroupIso.Deg2.R4 GroupIso.MatrixGroup

variable {R : RootPar} {f : CallSt}

/-- An element acting trivially on every factor module lies in the kernel of `actImage`. -/
theorem actImage_eq_one {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    {h : f.1.H} (hh : ∀ i, ρ i h = 1) : actImage f R ρ h = 1 := by
  funext i
  by_cases hk : kindOf f i = 0
  · simp only [actImage, MonoidHom.pi_apply, ite_eq_left hk, Pi.one_apply]
    exact Units.ext (hh i)
  · simp only [actImage, MonoidHom.pi_apply, ite_eq_right hk, MonoidHom.one_apply, Pi.one_apply]

/-- An element acting trivially on every factor module lies in the kernel of `auxImage`. -/
theorem auxImage_eq_one {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    {h : f.1.H} (hh : ∀ i, ρ i h = 1) : auxImage f R ρ h = 1 := by
  funext i
  by_cases hk : kindOf f i = 1
  · simp only [auxImage, MonoidHom.pi_apply, ite_eq_left hk, Pi.one_apply]
    exact Units.ext (hh i)
  · simp only [auxImage, MonoidHom.pi_apply, ite_eq_right hk, MonoidHom.one_apply, Pi.one_apply]

/-- **A normal classical core of bounded index exists** (the existence half of
`W3Bridge.normal_core`; `transport:joint-core`, `rewrite:step-local`): for a prepared call with `b ≤ b₀`, the
preimage `S` of `D × 1`, with `D ⊴ A` the classical product of `Prepared`, acts trivially on the
auxiliary modules, has image `D` on the active factors, has index at most
`b₀! · p^{(c + c_stab b₀) d}`, is normal in `H`, and contains every element acting trivially on all
factor modules. -/
theorem prepared_normal_core_exists {cst b0 : ℕ} (hf : Pre f R) (hp : Prepared f R cst)
    (hb : bnum f ≤ b0)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))
    (hρ : f.1.RepOK (decFp R.p) ρ) :
    ∃ S : Subgroup f.1.H, (∀ h ∈ S, auxImage f R ρ h = 1) ∧
      (∃ (cp : CentralProductPres) (π : cp.Cover →* ActTgt R f),
        cp.Valid R.p ∧ (∀ F ∈ cp.factors, F.Stable) ∧ π.range = S.map (actImage f R ρ) ∧
        NatAct R f cp π) ∧
      S.index ≤ b0.factorial * R.p ^ ((cst + R.cstab * b0) * R.d) ∧
      S.Normal ∧ ∀ h : f.1.H, (∀ i, ρ i h = 1) → h ∈ S := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  obtain ⟨cp, π, hcp, hfac, hle, hnorm, hidx, hnat⟩ := hp ρ hρ
  set α := actImage f R ρ with hα
  set β := auxImage f R ρ with hβ
  have hB := hf.hered ρ hρ
  -- `D × 1 ≤ J`: every factor lies in `α(ker β)` (`lem:joint-separation`)
  have hsep : ∀ j : cp.ι, (π.comp (MonoidHom.mulSingle (fun i : cp.ι => ↥(cp.factors[i]).group)
      j)).range ≤ β.ker.map α := by
    intro j
    have hF : cp.factors[j] ∈ cp.factors := List.getElem_mem _
    obtain ⟨hst, hna, hT⟩ := hfac _ hF
    exact quasisimple_sep_good α β hB _ (hcp.factors _ hF).1 (hcp.factors _ hF).2 hst
      (R4b.classicalFactor_quasisimple _ (hcp.factors _ hF).1 hst) hna hT _
      ((by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩ : (π.comp (MonoidHom.mulSingle
        (fun i : cp.ι => ↥(cp.factors[i]).group) j)).range ≤ π.range).trans hle)
  have hD : π.range ≤ β.ker.map α := by
    rintro _ ⟨x, rfl⟩
    rw [← Finset.noncommProd_mulSingle x]
    have hmem : (Finset.univ.noncommProd (fun i => Pi.mulSingle i (x i))
        fun i _ j _ _ => Pi.mulSingle_apply_commute x i j) ∈ (β.ker.map α).comap π :=
      Subgroup.noncommProd_mem _ _ fun i _ => hsep i ⟨x i, rfl⟩
    exact hmem
  -- the preimage `S` of `D × 1`
  set S : Subgroup f.1.H := π.range.comap α ⊓ β.ker with hS
  have hidxS : S.index ≤ R.p ^ (cst * R.d) * Nat.card β.range := by
    set D' : Subgroup α.range := π.range.subgroupOf α.range with hD'
    let θ : f.1.H →* α.range × β.range := α.rangeRestrict.prod β.rangeRestrict
    have hSθ : S = (D'.prod ⊥).comap θ := by
      ext h
      simp only [hS, Subgroup.mem_inf, Subgroup.mem_comap, MonoidHom.mem_ker, Subgroup.mem_prod,
        Subgroup.mem_bot, θ, MonoidHom.prod_apply, hD', Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, Subtype.ext h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, congrArg Subtype.val h2⟩
    rw [hSθ, Subgroup.index_comap]
    calc ((D'.prod ⊥).relIndex θ.range) = ((D'.prod ⊥).subgroupOf θ.range).index := rfl
      _ ≤ D'.index * Nat.card β.range := transport_joint_core_index θ.range D'
      _ ≤ R.p ^ (cst * R.d) * Nat.card β.range := Nat.mul_le_mul_right _ hidx
  refine ⟨S, fun h hh => hh.2, ⟨cp, π, hcp, fun F hF => (hfac F hF).1, ?_, hnat⟩, ?_,
    ⟨fun n hn g => ⟨?_, ?_⟩⟩, fun h hh => ⟨?_, auxImage_eq_one hh⟩⟩
  · apply le_antisymm
    · intro y hy
      obtain ⟨h, hh, rfl⟩ := hD hy
      exact ⟨h, ⟨hy, hh⟩, rfl⟩
    · rintro _ ⟨h, hh, rfl⟩
      exact hh.1
  · -- the index bound, as in `R4.prepared_core_exists`
    refine hidxS.trans ?_
    have hs := (auxCount_le_bnum hf).trans hb
    have hp1 : 1 ≤ R.p := hf.prime.one_lt.le
    have hBc := auxImage_card_le hf hρ
    have h1 : (Fintype.card (AuxBlk f)).factorial ≤ b0.factorial := Nat.factorial_le hs
    have h2 : (R.p ^ (R.cstab * R.d)) ^ Fintype.card (AuxBlk f) ≤
        (R.p ^ (R.cstab * R.d)) ^ b0 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ hp1) hs
    calc R.p ^ (cst * R.d) * Nat.card (auxImage f R ρ).range
        ≤ R.p ^ (cst * R.d) * (b0.factorial * (R.p ^ (R.cstab * R.d)) ^ b0) :=
          Nat.mul_le_mul_left _ (hBc.trans (Nat.mul_le_mul h1 h2))
      _ = b0.factorial * R.p ^ ((cst + R.cstab * b0) * R.d) := by
          rw [← pow_mul, ← mul_assoc, mul_comm (R.p ^ (cst * R.d)), mul_assoc, ← pow_add]
          congr 2
          ring
  · -- normality: `D ⊴ A`
    show α (g * n * g⁻¹) ∈ π.range
    rw [map_mul, map_mul, map_inv]
    exact hnorm _ ⟨g, rfl⟩ _ hn.1
  · show β (g * n * g⁻¹) = 1
    rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 hn.2, mul_one, mul_inv_cancel]
  · -- the kernel
    show α h ∈ π.range
    rw [actImage_eq_one hh]
    exact π.range.one_mem

end GroupIso.Deg2.W3Bridge
