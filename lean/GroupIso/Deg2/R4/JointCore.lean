import GroupIso.Deg2.R4.Core
import GroupIso.MatrixGroup.Basic

/-!
# The classical core of a prepared call (`transport:joint-core`, mathematical part)

`transport:joint-core` (proof of `transport:joint-core`), with `lem:joint-separation`
(`lem:joint-separation`; proof of `lem:joint-separation`) and `transport:hereditary`. This is the
mathematics behind the sub-step `joint_core` (`Deg2/R4/Core.lean`): for a prepared call, the
classical product `D = π(∏ G_i)` of `Prepared` satisfies `D × 1 ≤ J`, so its preimage
`H_D = θ⁻¹(D × 1)` in `H` acts trivially on the auxiliary modules, has image `D` on the active
factors (the condition `CoreSub`), and has index `[J : D × 1] ≤ [A : D] |B|` in `H`.

* `quasisimple_sep`: `lem:joint-separation` for one quasisimple factor `G → A`: if the simple
  central quotient of `G` is nonalternating of order above `T` and the image `B` has no such
  simple section, the image of `G` lies in `α(ker β)`. `quasisimple_sep_of_not_section` needs only
  that the simple central quotient is not a section of `B`, and `quasisimple_sep_good` derives
  this from the condition carried by the calls (`HeredGood`), which also covers the weaker
  separation hypothesis of `evaluation:weaker-exclusion`.
* `prepared_joint_core`: for a prepared call, the subgroup `H_D` exists, with the index bound.
  The factors of `Prepared` are quasisimple by `Cited.kleidmanLiebeck90_classical_quasisimple`
  (stable range, `n ≥ 64`); this is the hypothesis `hq`, stated for the presentation
  `ClassicalFactor` of `Deg2/Classical.lean`.
-/

namespace GroupIso.Deg2.R4

open GroupIso.Deg2.Alg GroupIso.MatrixGroup

universe u

/-- The simple central quotient of a quasisimple group is not commutative (it is perfect and
nontrivial). -/
theorem quasisimple_not_comm {G : Type u} [Group G] (hG : IsQuasisimple G) :
    ¬IsMulCommutative (G ⧸ Subgroup.center G) := by
  intro hc
  obtain ⟨hperf, hsimple⟩ := hG
  have hle := Subgroup.Normal.quotient_commutative_iff_commutator_le.1 hc
  rw [hperf] at hle
  obtain ⟨x, y, hxy⟩ := hsimple.toNontrivial.exists_pair_ne
  apply hxy
  induction x using QuotientGroup.induction_on with | H x => ?_
  induction y using QuotientGroup.induction_on with | H y => ?_
  exact QuotientGroup.eq.2 (hle (Subgroup.mem_top _))

/-- **The separation argument of `lem:joint-separation`** (proof of `lem:joint-separation`). Let
`α : Γ → A` and `β : Γ → B` be homomorphisms and `ψ : G → A` a homomorphism from a quasisimple
group with image in `α(Γ)`. If the simple central quotient `G/Z(G)` is not a section of `β(Γ)`,
then the image of `ψ` lies in `α(ker β)`. -/
theorem quasisimple_sep_of_not_section {Γ A B G : Type u} [Group Γ] [Group A] [Group B] [Group G]
    (α : Γ →* A) (β : Γ →* B) (hG : IsQuasisimple G)
    (hns : ¬IsSection (G ⧸ Subgroup.center G) β.range)
    (ψ : G →* A) (hψ : ψ.range ≤ α.range) : ψ.range ≤ β.ker.map α := by
  set Kb : Subgroup A := β.ker.map α with hKb
  -- `M = ψ⁻¹(Kb)` is normal in `G`
  set M : Subgroup G := Kb.comap ψ with hM
  have hMn : M.Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨k, hk, hkx⟩ := hx
    obtain ⟨h, hh⟩ := hψ ⟨g, rfl⟩
    refine ⟨h * k * h⁻¹, ?_, ?_⟩
    · show h * k * h⁻¹ ∈ β.ker
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 hk, mul_one,
        mul_inv_cancel]
    · rw [map_mul, map_mul, map_inv, hkx, hh, map_mul, map_mul, map_inv]
  by_contra hne
  have hMtop : M ≠ ⊤ := by
    intro htop
    apply hne
    rintro _ ⟨g, rfl⟩
    have : g ∈ M := htop ▸ Subgroup.mem_top g
    exact this
  have hMc : M ≤ Subgroup.center G := hG.le_center_of_normal hMn hMtop
  have hker : ψ.ker ≤ Subgroup.center G := fun g hg =>
    hMc (show ψ g ∈ Kb by rw [MonoidHom.mem_ker.1 hg]; exact Kb.one_mem)
  -- `G/Z(G)` is a quotient of `ψ(G)`
  let θ : ψ.range →* G ⧸ Subgroup.center G :=
    (QuotientGroup.map ψ.ker (Subgroup.center G) (MonoidHom.id G) hker).comp
      (QuotientGroup.quotientKerEquivRange ψ).symm.toMonoidHom
  have hθ : ∀ g : G, θ ⟨ψ g, g, rfl⟩ = (g : G ⧸ Subgroup.center G) := by
    intro g
    have : (QuotientGroup.quotientKerEquivRange ψ).symm ⟨ψ g, g, rfl⟩ = (g : G ⧸ ψ.ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    simp only [θ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this]
    rfl
  -- the subgroup `Γ' = α⁻¹(ψ(G))` and the map `Γ' → G/Z(G)`
  let Γi : Subgroup Γ := ψ.range.comap α
  let φ : Γi →* G ⧸ Subgroup.center G := θ.comp (α.subgroupComap ψ.range)
  let βi : Γi →* β.range := (β.rangeRestrict).comp Γi.subtype
  have hkerφ : βi.ker ≤ φ.ker := by
    intro h hh
    have hβ : β h.1 = 1 := by
      have := congrArg Subtype.val (MonoidHom.mem_ker.1 hh)
      exact this
    obtain ⟨g, hg⟩ := h.2
    have hgM : g ∈ M := show ψ g ∈ Kb from hg ▸ ⟨h.1, hβ, rfl⟩
    rw [MonoidHom.mem_ker]
    have e : α.subgroupComap ψ.range h = ⟨ψ g, g, rfl⟩ := Subtype.ext hg.symm
    simp only [φ, MonoidHom.comp_apply, e, hθ]
    exact (QuotientGroup.eq_one_iff g).2 (hMc hgM)
  let F : βi.range →* G ⧸ Subgroup.center G :=
    (QuotientGroup.lift βi.ker φ hkerφ).comp
      (QuotientGroup.quotientKerEquivRange βi).symm.toMonoidHom
  have hF : Function.Surjective F := by
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨h, hh⟩ := hψ ⟨g, rfl⟩
    have hhΓ : h ∈ Γi := ⟨g, hh.symm⟩
    refine ⟨(QuotientGroup.quotientKerEquivRange βi) (QuotientGroup.mk ⟨h, hhΓ⟩), ?_⟩
    simp only [F, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      QuotientGroup.lift_mk]
    have e : α.subgroupComap ψ.range ⟨h, hhΓ⟩ = ⟨ψ g, g, rfl⟩ := Subtype.ext hh
    simp only [φ, MonoidHom.comp_apply, e, hθ]
  -- so `G/Z(G)` is a section of `β(Γ)`
  exact hns ⟨βi.range, F, hF⟩

/-- **`lem:joint-separation` for one quasisimple factor** (`lem:joint-separation`; proof of `lem:joint-separation`). Let
`α : Γ → A` and `β : Γ → B` be homomorphisms, and suppose the nonalternating nonabelian simple
sections of `β(Γ)` have order at most `T` (`transport:hereditary`). If `ψ : G → A` is a
homomorphism from a quasisimple group with image in `α(Γ)`, whose simple central quotient is
nonalternating of order above `T`, then the image of `ψ` lies in `α(ker β)`: every `ψ(g)` is
`α(h)` for some `h` acting trivially through `β`. -/
theorem quasisimple_sep {Γ A B G : Type u} [Group Γ] [Group A] [Group B] [Group G]
    (α : Γ →* A) (β : Γ →* B) {T : ℕ} (hB : SimpleSectionBound β.range T) (hG : IsQuasisimple G)
    (hna : IsNonalternating (G ⧸ Subgroup.center G)) (hT : T < Nat.card (G ⧸ Subgroup.center G))
    (ψ : G →* A) (hψ : ψ.range ≤ α.range) : ψ.range ≤ β.ker.map α :=
  quasisimple_sep_of_not_section α β hG (fun hsec => by
    have hcard := hB (G ⧸ Subgroup.center G) hsec hG.2 (quasisimple_not_comm hG) hna
    omega) ψ hψ

/-- **`lem:joint-separation` for a selected classical factor, from the condition carried by the
calls** (`lem:joint-separation` with `transport:hereditary` and `evaluation:weaker-exclusion`). Suppose every simple section of `β(Γ)` has the
property `HeredGood weak p T` (alternating-dominance, or, in a run of the weaker kind, not a
selected classical simple group). If `F` is a valid classical factor over characteristic `p` in
the stable range, with quasisimple group and nonalternating simple central quotient of order
above `T`, then the image of any `ψ : F.group → A` with image in `α(Γ)` lies in `α(ker β)`. This
is `evaluation:weaker-exclusion`'s use of `lem:joint-separation`: `B₀/K ≇ C_i/Z(C_i)` gives
`D × 1 ≤ J`. -/
theorem quasisimple_sep_good {Γ A B : Type} [Group Γ] [Group A] [Group B]
    (α : Γ →* A) (β : Γ →* B) {weak : Bool} {p T : ℕ}
    (hB : SecGood (HeredGood weak p T) β.range) (F : ClassicalFactor) (hF : F.Valid)
    (hp : F.field.p = p) (hst : F.Stable) (hG : IsQuasisimple F.group)
    (hna : IsNonalternating (↥F.group ⧸ Subgroup.center ↥F.group))
    (hT : T < Nat.card (↥F.group ⧸ Subgroup.center ↥F.group))
    (ψ : F.group →* A) (hψ : ψ.range ≤ α.range) : ψ.range ≤ β.ker.map α :=
  quasisimple_sep_of_not_section α β hG (fun hsec => by
    rcases hB _ hsec hG.2 with h | ⟨-, h⟩
    · have hcard := h (quasisimple_not_comm hG) hna
      omega
    · exact (h F hF hp hst hna hT).false (MulEquiv.refl _)) ψ hψ

/-- **`transport:joint-core` for a prepared call** (`transport:joint-core`; proof of `transport:joint-core`: "the
subgroup fixes the selected alternating-dominant modules" and the index bound
`[J : D] ≤ [A : D] |B|`). Let `D = π(∏ G_i)` be the classical product of `Prepared`, and suppose
its factors are quasisimple (`hq`: `Cited.kleidmanLiebeck90_classical_quasisimple`, for the
stable range `n ≥ 64`). Then the preimage `S = {h ∈ H : ρ_U(h) ∈ D, ρ_aux(h) = 1}` of `D × 1`
acts trivially on the auxiliary modules, its image on the active factors is all of `D`
(`D × 1 ≤ J`, by `transport:hereditary` and `lem:joint-separation`), and
`[H : S] ≤ p^{c d} · |B|`, with `B` the auxiliary image. -/
theorem prepared_joint_core
    (hq : ∀ F : ClassicalFactor, F.Valid → F.Stable → IsQuasisimple F.group)
    {R : RootPar} {f : CallSt} {cst : ℕ} (hf : Pre f R) (hp : Prepared f R cst)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))
    (hρ : f.1.RepOK (decFp R.p) ρ) :
    ∃ S : Subgroup f.1.H, (∀ h ∈ S, auxImage f R ρ h = 1) ∧
      (∃ (cp : CentralProductPres) (π : cp.Cover →* ActTgt R f),
        cp.Valid R.p ∧ (∀ F ∈ cp.factors, F.Stable) ∧ π.range = S.map (actImage f R ρ) ∧
        NatAct R f cp π) ∧
      S.index ≤ R.p ^ (cst * R.d) * Nat.card (auxImage f R ρ).range := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  obtain ⟨cp, π, hcp, hfac, hle, -, hidx, hnat⟩ := hp ρ hρ
  set α := actImage f R ρ with hα
  set β := auxImage f R ρ with hβ
  have hB := hf.hered ρ hρ
  -- `D × 1 ≤ J`: every factor lies in `α(ker β)`
  have hsep : ∀ j : cp.ι, (π.comp (MonoidHom.mulSingle (fun i : cp.ι => ↥(cp.factors[i]).group)
      j)).range ≤ β.ker.map α := by
    intro j
    have hF : cp.factors[j] ∈ cp.factors := List.getElem_mem _
    obtain ⟨hst, hna, hT⟩ := hfac _ hF
    exact quasisimple_sep_good α β hB _ (hcp.factors _ hF).1 (hcp.factors _ hF).2 hst
      (hq _ (hcp.factors _ hF).1 hst) hna hT _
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
  refine ⟨S, fun h hh => hh.2, ⟨cp, π, hcp, fun F hF => (hfac F hF).1, ?_, hnat⟩, ?_⟩
  · apply le_antisymm
    · intro y hy
      obtain ⟨h, hh, rfl⟩ := hD hy
      exact ⟨h, ⟨hy, hh⟩, rfl⟩
    · rintro _ ⟨h, hh, rfl⟩
      exact hh.1
  · -- `S` is the preimage of `D' × 1` under `θ = (α, β) : H → α(H) × β(H)`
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

end GroupIso.Deg2.R4
