import GroupIso.ThreeTensor.TTI2.Deep.W17Ker.Kernel
import GroupIso.ThreeTensor.TTI2.Deep.W12Glue.Orig
import GroupIso.ThreeTensor.TTI2.Deep.G6.Joint

/-!
# The central product of quasisimple components on the original spaces

The structural input on the original spaces for `W16RunFacts.kerComm_mod_R` (the proof of
`tensor:affine-normalization`, `tensor:restriction-c-r`): `thm:large-component`(2) (`thm:large-component`) for the image of `H` on the three original spaces `U_0 ⊕ U_1 ⊕ U_2`, of dimension
`origSum f`, pulled back to `H`.

* `comap_isQuasisimpleMod`: quasisimplicity modulo a subgroup pulls back along a homomorphism.
* `origI`, `origRho`, `psiO`: the call with the original spaces as its three modules, the
  representation on them, and the joint action of `H` on `U_0 ⊕ U_1 ⊕ U_2`; `origJ_valid`: its
  matrix group is a valid input of `thm:large-component`.
* `opc_le_rSub`: `O_p` of the image on the original spaces acts trivially on their composition
  factors.
* `orig_structure`: on a call listing six modules, there are normal subgroups `O ≤ R` (the
  preimage of `O_p` of the image on the original spaces) and `N` (the preimage of the kernel
  `N_blk` of the permutation action on the blocks of `thm:group-1`), subgroups `Q_i`
  quasisimple modulo `O` and commuting modulo `O`, with `C = O ∏ Q_i ⊴ H` and
  `[N : C] ≤ p^{c·origSum f}`, and an action of `H` on a set of at most `origSum f` points whose
  kernel lies in `N`.
-/

namespace GroupIso.W18KerC

open GroupIso.MatrixGroup Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W12Glue (origSum)

/-! ### Pulling back along a homomorphism -/

section Pull

variable {Γ G : Type*} [Group Γ] [Group G]

/-- A subgroup quasisimple modulo `N` inside the image of `φ` pulls back to a subgroup
quasisimple modulo the preimage of `N`. -/
theorem comap_isQuasisimpleMod (φ : Γ →* G) {A N : Subgroup G} (hA : A ≤ φ.range)
    (h : IsQuasisimpleMod A N) : IsQuasisimpleMod (A.comap φ) (N.comap φ) := by
  obtain ⟨hNA, hn, hq⟩ := h
  let ι : A.comap φ →* A := (φ.comp (A.comap φ).subtype).codRestrict A fun x => x.2
  let θ : A.comap φ →* A ⧸ N.subgroupOf A := (QuotientGroup.mk' (N.subgroupOf A)).comp ι
  have hθ : Function.Surjective θ := by
    intro z
    obtain ⟨⟨a, ha⟩, rfl⟩ := QuotientGroup.mk'_surjective _ z
    obtain ⟨x, hx⟩ := hA ha
    refine ⟨⟨x, show φ x ∈ A from hx ▸ ha⟩, ?_⟩
    simp only [θ, MonoidHom.comp_apply]
    congr 1
    exact Subtype.ext hx
  have hker : θ.ker = (N.comap φ).subgroupOf (A.comap φ) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_comap]
    simp only [θ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf]
    rfl
  have hnorm : ((N.comap φ).subgroupOf (A.comap φ)).Normal := hker ▸ θ.normal_ker
  refine ⟨Subgroup.comap_mono hNA, hnorm, ?_⟩
  exact LC.isQuasisimple_of_mulEquiv
    ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective θ hθ)).symm hq

end Pull

/-! ### The original spaces as the arguments of a call -/

/-- The call with the original spaces `3, 4, 5` as its three modules. -/
def origI (I : QTMTInst) : QTMTInst :=
  { I with
    dims := [I.d 3, I.d 4, I.d 5]
    reps := I.reps.map fun r => [r.getD 3 [], r.getD 4 [], r.getD 5 []] }

/-- The representation of `H` on the original spaces, as modules of `origI I`. -/
def origRho {I : QTMTInst}
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) :
    (i : ℕ) → (origI I).H →* Matrix (Fin ((origI I).d i)) (Fin ((origI I).d i))
      (ZMod (origI I).field.p)
  | 0 => ρ 3
  | 1 => ρ 4
  | 2 => ρ 5
  | _ + 3 => 1

theorem origI_len (I : QTMTInst) : (origI I).dims.length = 3 := rfl

theorem origRho_eq {I : QTMTInst}
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) {i : ℕ}
    (hi : i < 3) (h : I.H) : origRho ρ i h = 1 ↔ ρ (3 + i) h = 1 := by
  interval_cases i <;> rfl

theorem origRho_repOK {I : QTMTInst}
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ) (h6 : I.dims.length = 6) :
    (origI I).RepOK (decFp (origI I).field.p) (origRho ρ) := by
  intro i hi
  rw [origI_len] at hi
  intro j hj σ hσ
  interval_cases i
  · have := hρ 3 (by omega) j hj σ hσ
    show ρ 3 _ = ((I.reps.map fun r => [r.getD 3 [], r.getD 4 [], r.getD 5 []]).map
      fun r => decMat (decFp I.field.p) (I.d 3) (I.d 3) (r.getD 0 [])).getD j 1
    rw [List.map_map]
    exact this
  · have := hρ 4 (by omega) j hj σ hσ
    show ρ 4 _ = ((I.reps.map fun r => [r.getD 3 [], r.getD 4 [], r.getD 5 []]).map
      fun r => decMat (decFp I.field.p) (I.d 4) (I.d 4) (r.getD 1 [])).getD j 1
    rw [List.map_map]
    exact this
  · have := hρ 5 (by omega) j hj σ hσ
    show ρ 5 _ = ((I.reps.map fun r => [r.getD 3 [], r.getD 4 [], r.getD 5 []]).map
      fun r => decMat (decFp I.field.p) (I.d 5) (I.d 5) (r.getD 2 [])).getD j 1
    rw [List.map_map]
    exact this

theorem origI_reps_len {I : QTMTInst} (h : I.reps.length = I.gens.length) :
    (origI I).reps.length = (origI I).gens.length := by
  simpa [origI] using h

theorem jDim_origI {f : CallSt} (h6 : f.1.dims.length = 6) :
    GroupIso.W9Deep.jDim (origI f.1) = origSum f := by
  simp [GroupIso.W9Deep.jDim, origSum, origIdx, h6, origI, QTMTInst.d]

/-- On a call listing six modules, the joint matrix group of the original spaces is a valid
matrix group. -/
theorem origJ_valid {R : TRoot} {f : CallSt} (hf : TInv R f) (h6 : f.1.dims.length = 6) :
    (GroupIso.W9Deep.jInst (origI f.1)).Valid := by
  have : Fact f.1.field.p.Prime := ⟨hf.ok.1.1⟩
  have : Fact (origI f.1).field.p.Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hρ' := origRho_repOK hρ h6
  have hlen := origI_reps_len hv.reps_len
  refine ⟨hf.ok.1.1, fun M hM => ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hM
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hr
    have hj' : j < (origI f.1).gens.length := by rw [← hlen]; exact hj
    obtain ⟨σ, hσ⟩ := hv.perms _ (List.getElem_mem hj')
    refine ⟨GroupIso.W6R4.wf_tensorMatP (p := f.1.field.p) _ _ _ _ _, ?_⟩
    have e := GroupIso.W10Deep.decMat_jGen hρ' hlen (by rw [origI_len]) hj' hσ
    rw [List.getD_eq_getElem _ _ hj] at e
    show IsUnit (decMat (decFp (origI f.1).field.p) (GroupIso.W9Deep.jDim (origI f.1))
      (GroupIso.W9Deep.jDim (origI f.1)) _).det
    rw [e, ← Matrix.isUnit_iff_isUnit_det]
    exact (Group.isUnit _).map (GroupIso.W10Deep.jHom (origRho ρ))
  · have hb := hv.budget
    have hdeg : f.1.field.deg = 1 := by rw [hf.ok.1.2.1]; rfl
    rw [hdeg, one_mul] at hb
    show f.1.field.p ^ GroupIso.W9Deep.jDim (origI f.1) ≤ f.1.budget
    rw [jDim_origI h6]
    exact le_trans (Nat.pow_le_pow_right hf.ok.1.1.pos (GroupIso.W12Glue.origSum_le_sum f)) hb

/-- The joint action of `H` on the original spaces `U_0 ⊕ U_1 ⊕ U_2`. -/
noncomputable def psiO {f : CallSt} [Fact (origI f.1).field.p.Prime]
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))) :
    f.1.H →* GLin (ZMod (origI f.1).field.p)
      (Vec (origI f.1).field.p (GroupIso.W9Deep.jDim (origI f.1))) :=
  GroupIso.W10Deep.rhoJ (origRho ρ)

/-- **`O_p` of the image on the original spaces acts trivially on their composition factors**
(`tensor:pairing-map-its-parameters` with `thm:group-1`(1), `thm:group-1`): an element of `H` whose action on the
original spaces lies in `O_p` of their joint matrix group acts trivially on every irreducible
invariant subquotient of every original space. The image of these elements on an original space
is a normal `p`-subgroup, whose fixed vectors modulo `W'` in `W` form an invariant subspace
strictly above `W'`. -/
theorem opc_le_rSub {f : CallSt} [hp : Fact f.1.field.p.Prime] (h6 : f.1.dims.length = 6)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    [Fact (origI f.1).field.p.Prime]
    (hnormal : ∀ x, psiO ρ x ∈ opc (GroupIso.W10Deep.GJ (origI f.1)) →
      ∀ a : f.1.H, psiO ρ (a * x * a⁻¹) ∈ opc (GroupIso.W10Deep.GJ (origI f.1))) :
    (opc (GroupIso.W10Deep.GJ (origI f.1))).comap (psiO ρ) ≤
      GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f) := by
  set ψ := psiO ρ with hψ
  set G := GroupIso.W10Deep.GJ (origI f.1)
  intro κ hκ i hi
  have hj' : origIdx f i = 3 + i := by simp [origIdx, h6]
  show GroupIso.W17Ker.TrivOn ρ (origIdx f i) κ
  generalize hjj : origIdx f i = j
  rw [hjj] at hj'
  set p := f.1.field.p
  intro W' W hW v hv
  let O : Subgroup f.1.H := (opc G).comap ψ
  let P : Subgroup (GLin (ZMod p) (Fin (f.1.d j) → ZMod p)) := O.map (GroupIso.W5Deep.rhoU ρ j)
  have hP : IsPGroup p P := by
    rintro ⟨u, x, hx, rfl⟩
    obtain ⟨q, hq, hqe⟩ := (hx : ψ x ∈ opc G)
    obtain ⟨n, hn⟩ := isPGroup_pCore p G ⟨q, hq⟩
    refine ⟨n, Subtype.ext ?_⟩
    have hq1 : (q : G) ^ p ^ n = 1 := by
      have := congrArg Subtype.val hn
      simpa using this
    have h1 : ψ (x ^ p ^ n) = ψ 1 := by
      rw [map_pow, map_one, ← hqe]
      have := congrArg Subtype.val hq1
      simpa using this
    have h2 := GroupIso.W10Deep.rhoJ_blocks (origRho ρ) (h' := 1) h1 hi
    have h3 : ρ (3 + i) (x ^ p ^ n) = 1 := (origRho_eq ρ hi _).1 (h2.trans (map_one _))
    rw [← hj'] at h3
    simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
    rw [← map_pow]
    refine Units.ext ?_
    rw [GroupIso.W5Deep.rhoU_apply, h3]
    ext w
    simp
  have hinv : ∀ X : Submodule (ZMod p) (Fin (f.1.d j) → ZMod p), GroupIso.W17Ker.Inv ρ j X →
      ∀ g ∈ P, ∀ u ∈ X, (g : (Fin (f.1.d j) → ZMod p) →ₗ[ZMod p] _) u ∈ X := by
    rintro X hX _ ⟨x, -, rfl⟩ u hu
    rw [GroupIso.W5Deep.rhoU_apply]
    exact hX x ⟨u, hu, rfl⟩
  obtain ⟨v0, hv0W, hv0W', hfix⟩ := exists_fixed_mod (p := p) P hP hW.2.2.1 (hinv W hW.2.1)
    (hinv W' hW.1)
  -- the fixed vectors modulo `W'`
  let F : Submodule (ZMod p) (Fin (f.1.d j) → ZMod p) :=
    { carrier := {u | u ∈ W ∧ ∀ x ∈ O, ρ j x *ᵥ u - u ∈ W'}
      add_mem' := fun {a b} ha hb => ⟨W.add_mem ha.1 hb.1, fun x hx => by
        have e : ρ j x *ᵥ (a + b) - (a + b) = (ρ j x *ᵥ a - a) + (ρ j x *ᵥ b - b) := by
          rw [Matrix.mulVec_add]; abel
        rw [e]; exact W'.add_mem (ha.2 x hx) (hb.2 x hx)⟩
      zero_mem' := ⟨W.zero_mem, fun x _ => by simp [W'.zero_mem]⟩
      smul_mem' := fun c a ha => ⟨W.smul_mem c ha.1, fun x hx => by
        have e : ρ j x *ᵥ (c • a) - c • a = c • (ρ j x *ᵥ a - a) := by
          rw [Matrix.mulVec_smul, smul_sub]
        rw [e]; exact W'.smul_mem c (ha.2 x hx)⟩ }
  have hW'F : W' ≤ F := fun u hu => ⟨hW.2.2.1.le hu, fun x _ =>
    W'.sub_mem (hW.1 x ⟨u, hu, rfl⟩) hu⟩
  have hFW : F ≤ W := fun u hu => hu.1
  have hFinv : GroupIso.W17Ker.Inv ρ j F := by
    rintro h _ ⟨u, hu, rfl⟩
    refine ⟨hW.2.1 h ⟨u, hu.1, rfl⟩, fun x hx => ?_⟩
    have hx' : h⁻¹ * x * h ∈ O := by
      show ψ (h⁻¹ * x * h) ∈ opc G
      have := hnormal x hx h⁻¹
      rwa [inv_inv] at this
    have e : ρ j x *ᵥ (Matrix.toLin' (ρ j h) u) - Matrix.toLin' (ρ j h) u =
        ρ j h *ᵥ (ρ j (h⁻¹ * x * h) *ᵥ u - u) := by
      have key : ρ j h * (ρ j h⁻¹ * ρ j x * ρ j h) = ρ j x * ρ j h := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one,
          Matrix.one_mul]
      rw [Matrix.toLin'_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        map_mul, map_mul, key]
    rw [e]
    exact hW.1 h ⟨_, hu.2 _ hx', rfl⟩
  have hv0F : v0 ∈ F := ⟨hv0W, fun x hx => by
    have := hfix _ ⟨x, hx, rfl⟩
    rwa [GroupIso.W5Deep.rhoU_apply, Matrix.toLin'_apply] at this⟩
  rcases hW.2.2.2 F hFinv hW'F hFW with hF | hF
  · exact absurd (hF ▸ hv0F) hv0W'
  · exact (hF ▸ hv : v ∈ F).2 κ hκ

/-- **The central product of the components on the original spaces** (`thm:large-component`(2),
`thm:large-component`, for the image of `H` on `U_0 ⊕ U_1 ⊕ U_2`, with `thm:group-1`; used in the proof of `tensor:affine-normalization`, `tensor:restriction-c-r`).

There is `c` such that on every call `f` satisfying the invariant `TInv` and listing six modules
(the three arguments and the three original spaces `origIdx f a = 3 + a`), for every
representation `ρ` with the listed matrices, there are normal subgroups `O` and `N` of `H`, a
family `Q_1, …, Q_r` of subgroups and an action `φ` of `H` on a finite set `X` such that:
`O ≤ R` (`W17Ker.rSub`: `O` acts trivially on the composition factors of the original spaces);
each `Q_i` is quasisimple modulo `O`; the `Q_i` commute modulo `O`; `C = O ⨆ Q_i` is normal in
`H`; `[N : C] ≤ p^{c · origSum f}`; `ker φ ≤ N`; and `|X| ≤ origSum f`.

Proof: `O`, `C`, `N` are the preimages of `O_p`, of the central product `C` of item 2 and of the
kernel `N_blk` of the permutation of the blocks, for `thm:large-component` run on the joint
action on the original spaces (`origI`, `psiO`), with `c = c₀ + 1` (`FactorSpec.index`); `φ` is
the permutation of the blocks (`LCSel.blockPerm`, at most `dim U` blocks); `O ≤ R` is
`opc_le_rSub`. -/
theorem orig_structure : ∃ c : ℕ, ∀ (R : TRoot) (f : CallSt), TInv R f →
    f.1.dims.length = 6 → ∀ [Fact f.1.field.p.Prime]
      (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
      f.1.RepOK (decFp (pOf f)) ρ →
      ∃ (O N : Subgroup f.1.H) (r : ℕ) (Q : Fin r → Subgroup f.1.H) (X : Type) (_ : Fintype X)
        (φ : f.1.H →* Equiv.Perm X),
        O.Normal ∧ N.Normal ∧ O ≤ GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f) ∧
        (∀ i, IsQuasisimpleMod (Q i) O) ∧
        (∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y * x⁻¹ * y⁻¹ ∈ O) ∧
        (∀ a : f.1.H, ∀ g ∈ O ⊔ ⨆ i, Q i, a * g * a⁻¹ ∈ O ⊔ ⨆ i, Q i) ∧
        (O ⊔ ⨆ i, Q i).relIndex N ≤ pOf f ^ (c * origSum f) ∧
        φ.ker ≤ N ∧ Fintype.card X ≤ origSum f := by
  refine ⟨GroupIso.W9Deep.lcC0 + 1, fun R f hf h6 _ ρ hρ => ?_⟩
  classical
  have hv := hf.ok.1.2.2
  have hpI : Fact (origI f.1).field.p.Prime := ⟨hf.ok.1.1⟩
  have hpJ : Fact (GroupIso.W9Deep.jInst (origI f.1)).p.Prime := ⟨hf.ok.1.1⟩
  have hρ' := origRho_repOK hρ h6
  have hlen := origI_reps_len hv.reps_len
  have h3 : 3 ≤ (origI f.1).dims.length := by rw [origI_len]
  have hval := origJ_valid hf h6
  have hS := GroupIso.W5Deep.flagA_spec _ hval
  have hcomp := GroupIso.W10Deep.lcAlg_spec le_rfl (GroupIso.W9Deep.jLC (origI f.1)) ⟨hval, hS⟩
  have hfac := hcomp.item2
  have := LCSel.finite_glin (p := (origI f.1).field.p) (d := GroupIso.W9Deep.jDim (origI f.1))
  set ψ := psiO ρ with hψ
  set G := GroupIso.W10Deep.GJ (origI f.1) with hG
  set o := GroupIso.W5Deep.flagA (GroupIso.W9Deep.jInst (origI f.1)) with ho
  set fac := (GroupIso.W9Deep.lcAlg GroupIso.W9Deep.lcC1 (GroupIso.W9Deep.jLC (origI f.1))).2.1
    with hfacdef
  have hex : ∀ g ∈ G, ∃ h, ψ h = g := fun g hg =>
    (GroupIso.W10Deep.mem_jInst_iff hρ' hlen hv.perms h3 g).1 hg
  have hmem : ∀ h, ψ h ∈ G := GroupIso.W10Deep.rhoJ_mem hρ' hlen hv.perms h3
  have hrange : G ≤ ψ.range := fun g hg => hex g hg
  have hfacG : ∀ i : Fin fac.length, factorQ G fac[i] ≤ G := fun i =>
    LCSel.factorQ_le (hfac.lifts _ (List.getElem_mem _)).1
  have hopcG : opc G ≤ G := LCSel.opc_le
  let O : Subgroup f.1.H := (opc G).comap ψ
  let N : Subgroup f.1.H := (nblk _ _ G o).comap ψ
  let Q : Fin fac.length → Subgroup f.1.H := fun i => (factorQ G fac[i]).comap ψ
  have hkerO : ψ.ker ≤ O := fun x hx => by
    show ψ x ∈ opc G
    rw [MonoidHom.mem_ker.1 hx]; exact Subgroup.one_mem _
  -- `O ⨆ Q_i` is the preimage of `C`
  have hmapEq : (O ⊔ ⨆ i, Q i).map ψ = centralC G fac := by
    rw [Subgroup.map_sup, Subgroup.map_iSup, centralC, LCSel.iSup_factorQ_eq]
    congr 1
    · exact Subgroup.map_comap_eq_self (hopcG.trans hrange)
    · exact iSup_congr fun i => Subgroup.map_comap_eq_self ((hfacG i).trans hrange)
  have hsupEq : O ⊔ ⨆ i, Q i = (centralC G fac).comap ψ := by
    rw [← hmapEq, Subgroup.comap_map_eq, sup_eq_left.2 (hkerO.trans le_sup_left)]
  have hφmem : ∀ h, ψ h ∈ G := hmem
  let φ : f.1.H →* Equiv.Perm (LCSel.blockSet _ _ o) :=
    (LCSel.blockPerm hS).comp (ψ.codRestrict G hφmem)
  refine ⟨O, N, fac.length, Q, LCSel.blockSet _ _ o, inferInstance, φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact ⟨fun x hx a => by
      show ψ (a * x * a⁻¹) ∈ opc G
      rw [map_mul, map_mul, map_inv]
      exact LCSel.opc_conj (hmem a) hx⟩
  · refine ⟨fun x hx a => ?_⟩
    show ψ (a * x * a⁻¹) ∈ nblk _ _ G o
    by_cases ht : 0 < FlagOut.t o
    · rw [map_mul, map_mul, map_inv]
      exact LCSel.nblk_conj hS ht (hmem a) hx
    · unfold nblk
      rw [Subgroup.mem_iInf]
      intro s
      exact absurd s.2 (by omega)
  · exact opc_le_rSub h6 (fun x hx a => by
      show ψ (a * x * a⁻¹) ∈ opc G
      rw [map_mul, map_mul, map_inv]
      exact LCSel.opc_conj (hmem a) hx)
  · intro i
    exact comap_isQuasisimpleMod ψ ((hfacG i).trans hrange)
      (hfac.quasisimple _ (List.getElem_mem _))
  · intro i k hik x hx y hy
    show ψ (x * y * x⁻¹ * y⁻¹) ∈ opc G
    simp only [map_mul, map_inv]
    have hpw := List.pairwise_iff_getElem.1 hfac.commute
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with h | h
    · exact hpw i k i.2 k.2 h _ hx _ hy
    · have := (opc G).inv_mem (hpw k i k.2 i.2 h _ hy _ hx)
      have e : ψ x * ψ y * (ψ x)⁻¹ * (ψ y)⁻¹ = (ψ y * ψ x * (ψ y)⁻¹ * (ψ x)⁻¹)⁻¹ := by group
      rw [e]
      exact this
  · intro a g hg
    rw [hsupEq] at hg ⊢
    show ψ (a * g * a⁻¹) ∈ centralC G fac
    rw [map_mul, map_mul, map_inv]
    exact hfac.normal _ (hmem a) _ hg
  · rw [hsupEq, Subgroup.relIndex_comap, Subgroup.map_comap_eq, ← jDim_origI h6]
    exact le_trans (Subgroup.relIndex_le_of_le_right inf_le_right
      Subgroup.index_ne_zero_of_finite) hfac.index
  · intro x hx
    exact LCSel.mem_nblk_of_blockPerm hS (h := ψ.codRestrict G hφmem x) hx
  · rw [Fintype.card_coe, ← jDim_origI h6]
    exact LCSel.card_blockSet_le hS

end GroupIso.W18KerC
