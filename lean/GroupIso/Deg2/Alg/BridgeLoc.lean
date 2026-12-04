import GroupIso.Deg2.Alg.BridgeSteps
import GroupIso.Deg2.R4b.KerTrans

/-!
# The local call of the cubic template at a prepared call

`thm:deg3` (the data of a local call of the proof of `thm:deg3`), `transport:joint-core`
(`transport:joint-core`). At a prepared call `f` with `b ≤ b₀`, `locOf` assembles the local call
`ThreeTensor.Alg.LocInst` with base the instance `f.1` of the call (the caller's presentation):

* the kernel `R₀` of the joint action on the factor modules: `R4b.kerGens`, the pointwise
  stabilizer of the vectors (`Cited.sims71_pointwiseStabilizer`);
* generators of `H_D`: the sub-step `normal_core`;
* a transversal of `H_D` in `H`: the coset enumeration `R4.coset_reps`, through `R4.jointOf`;
* the cover `Ĥ = H_D` (`cm = m`, `cGens = cImg = gD`) and the natural modules: the sub-step
  `natural_modules`.

`locOf_valid`: the assembled local call is valid (`LocInst.Valid`), from the specifications of the
parts.
-/

namespace GroupIso.Deg2.W3Bridge

open GroupIso.Deg2.Alg GroupIso.Deg2.R4 GroupIso.Deg2.R4b GroupIso.ThreeTensor.Alg
  Turing.MultiTapeTM

/-- **The local call at `f`** (`thm:deg3`): base `f.1`, kernel generators
`kerGens pws f.1`, generators `gD = ng f` of `H_D`, the coset representatives of `R4.jointOf`,
cover `Ĥ = H_D`, and the natural modules `nm (f, gD)`. -/
def locOf (ng : CallSt → List (List ℕ)) (cr : ℕ × List (List ℕ) × List (List ℕ) × ℕ → List (List ℕ))
    (nm : CallSt × List (List ℕ) → List ℕ × List (List FMat)) (pws : PermGrp × List ℕ → ElemsOut)
    (b0 cst cstab : ℕ) (f : CallSt) : LocInst :=
  ⟨f.1, kerGens pws f.1, ng f, (jointOf ng cr b0 cst cstab f).1, f.1.m, ng f, ng f,
    (nm (f, ng f)).1, (nm (f, ng f)).2⟩

/-- Homomorphisms on `genGroup m gens` are determined by their values on the generators. -/
theorem homOnGens_eq {m : ℕ} {M : Type*} [Group M] {gens : List (List ℕ)} {vals : List M}
    {φ ψ : genGroup m gens →* M} (hφ : HomOnGens gens vals φ) (hψ : HomOnGens gens vals ψ) :
    φ = ψ := by
  ext1 ⟨σ, hσ⟩
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    exact (hφ j hj x hxl).trans (hψ j hj x hxl).symm
  | one => exact (map_one φ).trans (map_one ψ).symm
  | mul x y hx hy ihx ihy =>
    have e := map_mul φ ⟨x, hx⟩ ⟨y, hy⟩
    have e' := map_mul ψ ⟨x, hx⟩ ⟨y, hy⟩
    exact e.trans (ihx ▸ ihy ▸ e'.symm)
  | inv x hx ih =>
    have e := map_inv φ ⟨x, hx⟩
    have e' := map_inv ψ ⟨x, hx⟩
    exact e.trans (ih ▸ e'.symm)

/-- The inclusion of `⟨gs⟩` takes the listed values on its generators. -/
theorem homOnGens_subtype {m : ℕ} (gs : List (List ℕ)) :
    HomOnGens gs (gs.map (decPerm m)) (genGroup m gs).subtype := by
  intro j hj σ hσ
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, decPerm_eq hσ]
  rfl

variable {R : RootPar}

/-- The specification of the coset enumeration (`R4.coset_reps`). -/
def CrOK (cr : ℕ × List (List ℕ) × List (List ℕ) × ℕ → List (List ℕ)) : Prop :=
  ∀ m gens gK N, PermsOK m gens → PermsOK m gK → genGroup m gK ≤ genGroup m gens →
    ((genGroup m gK).subgroupOf (genGroup m gens)).index ≤ N →
    CosetsOK m gens gK (cr (m, gens, gK, N))

/-- The base of a call with three positions is a valid degree-3 instance. -/
theorem validFp_of_pre {f : CallSt} (hf : Pre f R) (hr : R.r = 3) : f.1.ValidFp 3 := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  exact ⟨hf.prime, rfl, hr ▸ hf.valid⟩

/-- The specification of `R4.joint_core`, read with the permutation degree of the instance. -/
theorem jointOut_facts {f : CallSt} (hf : Pre f R) {o : List (List ℕ) × List (List ℕ)}
    (hjo : JointOut R f o) :
    PermsOK f.1.m o.2 ∧ genGroup f.1.m o.2 ≤ f.1.H ∧
      (∀ l ∈ o.1, ∃ σ, PermRep f.1.m l σ ∧ σ ∈ f.1.H) ∧
      ∀ g ∈ f.1.H, ∃ l ∈ o.1, ∃ σ, PermRep f.1.m l σ ∧ σ⁻¹ * g ∈ genGroup f.1.m o.2 := by
  obtain ⟨⟨fl, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  exact ⟨hjo.gens, genGroup_le hjo.gens_mem, hjo.reps, hjo.cover⟩

/-- The specification of `R4.joint_gens`, read with the permutation degree of the instance. -/
theorem jointGens_facts {f : CallSt} (hf : Pre f R) {b0 cst : ℕ} {gD : List (List ℕ)}
    (hjg : JointGens R b0 cst f gD) : PermsOK f.1.m gD ∧ genGroup f.1.m gD ≤ f.1.H := by
  obtain ⟨⟨fl, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  exact ⟨hjg.gens, genGroup_le hjg.gens_mem⟩

/-- `NormalCore.ker_le`, read over the field of the instance. -/
theorem kerLe_facts {f : CallSt} (hf : Pre f R) {b0 cst : ℕ} {gD : List (List ℕ)}
    (hng : NormalCore R b0 cst f gD) :
    ∀ ρ, f.1.RepOK (decFp f.1.field.p) ρ → ∀ h : f.1.H, (∀ i, ρ i h = 1) →
      h.1 ∈ genGroup f.1.m gD := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  exact hng.ker_le

/-- **The local call is valid** (`thm:deg3`): from `normal_core`, the coset
enumeration, the kernel generators (`R4b.kerGens_spec`) and `natural_modules`. -/
theorem locOf_valid {ng : CallSt → List (List ℕ)}
    {cr : ℕ × List (List ℕ) × List (List ℕ) × ℕ → List (List ℕ)}
    {nm : CallSt × List (List ℕ) → List ℕ × List (List FMat)} {pws : PermGrp × List ℕ → ElemsOut}
    {b0 cst : ℕ} (hcr : CrOK cr) (hpws : PwsOK pws) (hr : R.r = 3) (hB : R.Bounds) {f : CallSt}
    (hf : Pre f R) (hng : NormalCore R b0 cst f (ng f)) (hnm : NatOK f (ng f) (nm (f, ng f))) :
    (locOf ng cr nm pws b0 cst R.cstab f).Valid := by
  have hjo : JointOut R f (jointOf ng cr b0 cst R.cstab f) :=
    jointOut_jointOf hcr hB (by omega) hf hng.joint
  obtain ⟨hgDp, hgDle, hrepsH, hcov⟩ := jointOut_facts hf hjo
  have hkl := kerLe_facts hf hng
  have hval := validFp_of_pre hf hr
  obtain ⟨hprime, hfield, hv⟩ := hval
  have : Fact f.1.field.p.Prime := ⟨hprime⟩
  have hdeg : f.1.field.deg = 1 := by rw [hfield]; rfl
  obtain ⟨ρ₀, hρ₀⟩ := hv.rep
  -- the kernel
  have hker : ∀ ρ, f.1.RepOK (decFp f.1.field.p) ρ → PermsOK f.1.m (kerGens pws f.1) ∧
      genGroup f.1.m (kerGens pws f.1) = (bdHom ρ).ker.map f.1.H.subtype :=
    fun ρ hρ => kerGens_spec hpws hv hdeg hρ
  refine
    { base := ⟨hprime, hfield, hv⟩
      perms := ⟨(hker ρ₀ hρ₀).1, hgDp, fun l hl => ?_, hgDp, hgDp⟩
      cImg_len := rfl
      natReps_len := hnm.natReps_len
      natReps_wf := hnm.natReps_wf
      ker_le := ?_
      hd_le := hgDle
      hd_normal := hng.normal
      ker_normal := ?_
      reps_mem := ?_
      reps_cover := ?_
      ker_trivial := ?_
      cover := ?_
      natRep := hnm.natRep
      cover_ker := ?_
      classical := hnm.classical
      fixedCopies := hnm.fixedCopies
      natBudget := hnm.natBudget }
  · -- the coset representatives are permutations
    obtain ⟨σ, hσ, -⟩ := hrepsH l hl
    exact ⟨σ, hσ⟩
  · -- `R₀ ≤ H_D`
    show genGroup f.1.m (kerGens pws f.1) ≤ genGroup f.1.m (ng f)
    intro σ hσ
    rw [(hker ρ₀ hρ₀).2] at hσ
    obtain ⟨h, hh, rfl⟩ := hσ
    exact hkl ρ₀ hρ₀ h ((bdHom_eq_one_iff ρ₀ h).1 hh)
  · -- `R₀ ⊴ H`
    intro σ hσ k hk
    have hσ' : σ ∈ f.1.H := hσ
    have hk' : k ∈ genGroup f.1.m (kerGens pws f.1) := hk
    show σ * k * σ⁻¹ ∈ genGroup f.1.m (kerGens pws f.1)
    rw [(hker ρ₀ hρ₀).2] at hk' ⊢
    obtain ⟨h, hh, rfl⟩ := hk'
    have hh1 : bdHom ρ₀ h = 1 := hh
    have hc : (⟨σ, hσ'⟩ : f.1.H) * h * (⟨σ, hσ'⟩ : f.1.H)⁻¹ ∈ (bdHom ρ₀).ker := by
      show bdHom ρ₀ _ = 1
      rw [map_mul, map_mul, hh1, mul_one, ← map_mul, mul_inv_cancel, map_one]
    exact Subgroup.mem_map.2 ⟨_, hc, rfl⟩
  · -- the representatives lie in `H`
    show ∀ l ∈ (jointOf ng cr b0 cst R.cstab f).1, decPerm f.1.m l ∈ f.1.H
    intro l hl
    obtain ⟨σ, hσ, hσH⟩ := hrepsH l hl
    rw [decPerm_eq hσ]
    exact hσH
  · -- the representatives cover `H` modulo `H_D`
    show ∀ h ∈ f.1.H, ∃ l ∈ (jointOf ng cr b0 cst R.cstab f).1,
      (decPerm f.1.m l)⁻¹ * h ∈ genGroup f.1.m (ng f)
    intro g hg
    obtain ⟨l, hl, σ, hσ, hσg⟩ := hcov g hg
    exact ⟨l, hl, by rw [decPerm_eq hσ]; exact hσg⟩
  · -- `R₀` acts trivially on `Z`
    show ∀ ρ, f.1.RepOK (decFp f.1.field.p) ρ → ∀ r : f.1.H,
      r.1 ∈ genGroup f.1.m (kerGens pws f.1) → f.1.L ρ r = 1
    intro ρ hρ r hr0'
    rw [(hker ρ hρ).2] at hr0'
    obtain ⟨h, hh, hhr⟩ := hr0'
    have : h = r := Subtype.ext hhr
    subst this
    exact L_ker hh
  · -- the cover is the inclusion of `H_D`
    exact ⟨(genGroup f.1.m (ng f)).subtype, homOnGens_subtype (ng f), fun g => g.2, fun h hh =>
      ⟨⟨h, hh⟩, 1, Subgroup.one_mem _, (mul_one _).symm⟩⟩
  · -- the covering kernel lies in `R₀`
    intro ρN hρN κ hκ g hg
    have hκe : κ = (genGroup f.1.m (ng f)).subtype := homOnGens_eq hκ (homOnGens_subtype (ng f))
    subst hκe
    have hgI : g.1 ∈ f.1.H := hgDle g.2
    have htriv := hnm.faithful ρN hρN g hg ρ₀ hρ₀ ⟨g.1, hgI⟩ rfl
    show g.1 ∈ genGroup f.1.m (kerGens pws f.1)
    rw [(hker ρ₀ hρ₀).2]
    exact ⟨⟨g.1, hgI⟩, (bdHom_eq_one_iff ρ₀ _).2 htriv, rfl⟩

end GroupIso.Deg2.W3Bridge
