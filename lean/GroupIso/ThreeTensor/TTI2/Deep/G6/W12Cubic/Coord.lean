import GroupIso.ThreeTensor.TTI2.Deep.G6.JInv
import GroupIso.ThreeTensor.Alg3.W5Cubic.Coord

/-!
# Step G6: `Z` and `J(Z)` as the cubic module of `D̂` and its pairing submodule

Supporting lemmas for `GroupIso.W11Deep.g6_cubic` (the application of `tensor:cubic-cohomology`
at `tensor:change-origin-h` in the construction of `tensor:affine-normalization`). For a call
reaching Step G6, with `Z = V_0 ⊗ V_1 ⊗ V_2` in the Kronecker coordinates of `TTI.rootShape`:

* `Ψ0 d`: the coordinates of `Z` (`W4Deep.eG`) identify it with the Mathlib tensor product
  `F^{d_0} ⊗ (F^{d_1} ⊗ F^{d_2})`; `Ψ0_shapeMat`: the action of `h ∈ H` on `Z` is `cubeRep` of the
  three matrix representations;
* `vmat`: the coordinates `a_j d_l + a_l` of `V_j ⊗ V_l` as `d_j × d_l` matrices; `vmat_kron`:
  the Kronecker product acts by `β ↦ A β Bᵀ`; `Ψ0_ins0` etc.: the listed insertions
  `κ_i(e_a ⊗ η)` (`W10Deep.ins0`, …) are the insertions `W5Cubic.ins₀`, … of `vmat η`;
* `Dh C f ρ`: the preimage `D̂ ≤ H` of the selected classical product `D` (the elements `h` with
  `W11Deep.InD C f ρ h`, `tensor:pairing-map-its-parameters`), as a subgroup;
* `mem_bSp_iff_Dh`: the listed basis of `B_i = (V_j ⊗ V_l)^D` (`W9Deep.bSp`, `tensor:pairing-map-its-parameters`) spans exactly the vectors fixed by `D̂`;
* `mem_jSpan_iff`: the span `J(Z)` of `W9Deep.jBasis` is, in these coordinates, the pairing
  submodule `J(T)` of `tensor:pairing-submodule` for the three
  representations of `D̂` ("This is the prime-field form of the maps in Definition
  `tensor:pairing-submodule`", `tensor:pairing-map-its-parameters`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W12Cubic

open Matrix GroupIso.Classical
open GroupIso.W5Cubic (mRep mRep_apply cE invSub insSpan ins₀ ins₁ ins₂ map_cE_pairingSub
  cE_cubeRep)
open GroupIso.MatrixGroup (liftGroup matGroup matLin)
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (Tri eG eG_val eG_apply mulVec_root)
open GroupIso.W9Deep
open GroupIso.W10Deep
open scoped TensorProduct

/-! ### Coordinates -/

section Coords

variable {F : Type} [Field F]

/-- The coordinates `a_j d_l + a_l` of `F^{a b}` as `a × b` matrices. -/
noncomputable def vmat {a b : ℕ} : (Fin (a * b) → F) ≃ₗ[F] Matrix (Fin a) (Fin b) F :=
  (LinearEquiv.funCongrLeft F F finProdFinEquiv).trans (LinearEquiv.curry F F (Fin a) (Fin b))

theorem vmat_apply {a b : ℕ} (η : Fin (a * b) → F) (i : Fin a) (j : Fin b) :
    vmat η i j = η (finProdFinEquiv (i, j)) := rfl

/-- **The Kronecker product acts on matrix coordinates by `β ↦ A β Bᵀ`.** -/
theorem vmat_kron {a b : ℕ} (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F)
    (η : Fin (a * b) → F) : vmat (GroupIso.kron A B *ᵥ η) = A * vmat η * Bᵀ := by
  ext i j
  rw [vmat_apply, kron_mulVec_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, vmat_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem kron_fix_iff {a b : ℕ} (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F)
    (η : Fin (a * b) → F) : GroupIso.kron A B *ᵥ η = η ↔ A * vmat η * Bᵀ = vmat η := by
  rw [← vmat_kron]
  exact ⟨fun h => by rw [h], fun h => vmat.injective h⟩

variable (d : ℕ → ℕ)

/-- **The coordinates of `Z = V_0 ⊗ V_1 ⊗ V_2`** (`TTI.rootShape`) as the Mathlib tensor
product. -/
noncomputable def Ψ0 : (Fin (shapeDim d rootShape) → F) ≃ₗ[F]
    (Fin (d 0) → F) ⊗[F] ((Fin (d 1) → F) ⊗[F] (Fin (d 2) → F)) :=
  (LinearEquiv.funCongrLeft F F (eG d)).trans cE.symm

theorem cE_Ψ0 (w : Fin (shapeDim d rootShape) → F) (t : Tri d) : cE (Ψ0 d w) t = w (eG d t) := by
  show cE (cE.symm _) t = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- **The action on `Z` is the cubic tensor action.** -/
theorem Ψ0_shapeMat {G : Type} [Group G] (p : ℕ)
    (M : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) F) (g : G)
    (w : Fin (shapeDim d rootShape) → F) :
    Ψ0 d (shapeMat p d (fun i => M i g) rootShape *ᵥ w) =
      cubeRep (mRep (M 0)) (mRep (M 1)) (mRep (M 2)) g (Ψ0 d w) := by
  apply cE.injective
  funext ⟨a, b, c⟩
  rw [cE_cubeRep, cE_Ψ0, mulVec_root]
  simp only [GroupIso.ThreeTensor.tensorAct, cE_Ψ0, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem Ψ0_ins0 (a : Fin (d 0)) (η : Fin (d 1 * d 2) → F) :
    cE (Ψ0 d (ins0 d a η)) = ins₀ a (vmat η) := by
  funext t
  rw [cE_Ψ0]
  simp only [ins0, Equiv.symm_apply_apply, ins₀, LinearMap.coe_mk, AddHom.coe_mk, vmat_apply]

theorem Ψ0_ins1 (a : Fin (d 1)) (η : Fin (d 0 * d 2) → F) :
    cE (Ψ0 d (ins1 d a η)) = ins₁ a (vmat η) := by
  funext t
  rw [cE_Ψ0]
  simp only [ins1, Equiv.symm_apply_apply, ins₁, LinearMap.coe_mk, AddHom.coe_mk, vmat_apply]

theorem Ψ0_ins2 (a : Fin (d 2)) (η : Fin (d 0 * d 1) → F) :
    cE (Ψ0 d (ins2 d a η)) = ins₂ a (vmat η) := by
  funext t
  rw [cE_Ψ0]
  simp only [ins2, Equiv.symm_apply_apply, ins₂, LinearMap.coe_mk, AddHom.coe_mk, vmat_apply]

end Coords

/-! ### The preimage of `D` and the invariant pairings -/

section Calls

/-- **The preimage `D̂ ≤ H` of the selected classical product `D`** (`tensor:pairing-map-its-parameters`): the
elements whose joint action lies in the group generated by the listed lifts of generators of `D`
and `O_p` of the joint matrix group (`W11Deep.InD`). -/
noncomputable def Dh (C : ℕ) (f : CallSt) [Fact f.1.field.p.Prime]
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)) :
    Subgroup f.1.H :=
  (liftGroup (GJ f.1) (dG C f.1)).comap (rhoJ ρ)

theorem mem_Dh {C : ℕ} {f : CallSt} [Fact f.1.field.p.Prime]
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
    {h : f.1.H} : h ∈ Dh C f ρ ↔ rhoJ ρ h ∈ liftGroup (GJ f.1) (dG C f.1) := Iff.rfl

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact f.1.field.p.Prime]
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
  (hρ : f.1.RepOK (decFp f.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg f k)
include hf hC hρ hirr

/-- **The listed basis of `B = (V_j ⊗ V_l)^D` spans the vectors fixed by `D̂`** (`tensor:pairing-map-its-parameters`): `η` lies in the span of `W9Deep.bSp C f.1 j l` if and only if
`(ρ_j(h) ⊗ ρ_l(h)) η = η` for every `h ∈ D̂`. The listed lifts of generators of `D` are joint
matrices of elements of `D̂` (`W10Deep.lift_blocks`), and `O_p` of the joint group acts trivially
on the irreducible arguments (`W10Deep.opc_blocks`). -/
theorem mem_bSp_iff_Dh {j l : ℕ} (hj : j < 3) (hl : l < 3)
    (η : Fin (f.1.d j * f.1.d l) → ZMod f.1.field.p) :
    η ∈ spanVecs (decFp f.1.field.p) (f.1.d j * f.1.d l) (bSp C f.1 j l) ↔
      ∀ h ∈ Dh C f ρ, GroupIso.kron (ρ j h) (ρ l h) *ᵥ η = η := by
  have hv := hf.ok.1.2.2
  have h3 := dims3 hf
  rw [mem_bSp_iff rfl j l]
  constructor
  · intro hgen
    set Kz : f.1.H → Matrix (Fin (f.1.d j * f.1.d l)) (Fin (f.1.d j * f.1.d l))
      (ZMod f.1.field.p) := fun z => GroupIso.kron (ρ j z) (ρ l z) with hKz
    have hKmul : ∀ a b, Kz (a * b) = Kz a * Kz b := fun a b => by
      simp only [hKz, map_mul, GroupIso.kron_mul]
    have hKone : Kz 1 = 1 := by simp only [hKz, map_one, GroupIso.kron_one]
    have hKinv : ∀ a, Kz a⁻¹ * Kz a = 1 := fun a => by rw [← hKmul, inv_mul_cancel, hKone]
    let T : Subgroup f.1.H :=
      { carrier := {z | Kz z *ᵥ η = η}
        one_mem' := by show Kz 1 *ᵥ η = η; rw [hKone, one_mulVec]
        mul_mem' := fun {a b} ha hb => by
          show Kz (a * b) *ᵥ η = η
          rw [hKmul, ← mulVec_mulVec, show Kz b *ᵥ η = η from hb, show Kz a *ᵥ η = η from ha]
        inv_mem' := fun {a} ha => by
          show Kz a⁻¹ *ᵥ η = η
          conv_lhs => rw [← show Kz a *ᵥ η = η from ha]
          rw [mulVec_mulVec, hKinv, one_mulVec] }
    have hS : liftGroup (GJ f.1) (dG C f.1) ≤ T.map (rhoJ ρ) := by
      refine sup_le ((Subgroup.closure_le _).2 ?_) ?_
      · rintro g ⟨M, hM, hgM⟩
        obtain ⟨y, hyM, -⟩ := lift_blocks hf hC hρ hM
        refine ⟨y, ?_, Units.ext ?_⟩
        · show Kz y *ᵥ η = η
          have e1 := hgen M hM
          have e2 : decMat (decFp f.1.field.p) (f.1.d j * f.1.d l) (f.1.d j * f.1.d l)
              (kronJ f.1 j l M) = Kz y := decMat_kronJ hyM hj hl
          rw [← e2]; exact e1
        · rw [rhoJ_apply, hgM, matLin, hyM]
      · intro g hg
        have hgH : g ∈ GJ f.1 := by
          obtain ⟨q, -, rfl⟩ := hg; exact q.2
        obtain ⟨z, rfl⟩ := (mem_jInst_iff hρ hv.reps_len hv.perms h3 g).1 hgH
        refine ⟨z, ?_, rfl⟩
        have e1 := opc_blocks hρ hv.reps_len hv.perms h3 hj (hirr j hj ρ hρ) hg
        have e2 := opc_blocks hρ hv.reps_len hv.perms h3 hl (hirr l hl ρ hρ) hg
        show GroupIso.kron (ρ j z) (ρ l z) *ᵥ η = η
        rw [e1, e2, GroupIso.kron_one, one_mulVec]
    intro w hw
    obtain ⟨z, hz, e⟩ := hS hw
    have e1 := rhoJ_blocks ρ e hj
    have e2 := rhoJ_blocks ρ e hl
    show Kz w *ᵥ η = η
    have : Kz w = Kz z := by simp only [hKz, e1, e2]
    rw [this]; exact hz
  · intro hD M hM
    obtain ⟨y, hyM, -⟩ := lift_blocks hf hC hρ hM
    have hy : y ∈ Dh C f ρ := by
      refine Subgroup.mem_sup_left (Subgroup.subset_closure ⟨M, hM, ?_⟩)
      rw [rhoJ_apply, matLin, hyM]
    rw [decMat_kronJ hyM hj hl]
    exact hD y hy

end Calls

/-! ### The coordinates of a call -/

section Inst

variable {F : Type} [Field F]

/-- The coordinates of `Z` for an instance of shape `TTI.rootShape`, as triples of indices. -/
noncomputable def eT (I : QTMTInst) (hs : I.shape = rootShape) : Tri I.d ≃ Fin I.D :=
  (eG I.d).trans (finCongr (by rw [QTMTInst.D, hs]))

/-- **The coordinates of `Z = V_0 ⊗ V_1 ⊗ V_2`** of an instance of shape `TTI.rootShape`, as the
Mathlib tensor product. -/
noncomputable def ΨI (I : QTMTInst) (hs : I.shape = rootShape) : (Fin I.D → F) ≃ₗ[F]
    (Fin (I.d 0) → F) ⊗[F] ((Fin (I.d 1) → F) ⊗[F] (Fin (I.d 2) → F)) :=
  (LinearEquiv.funCongrLeft F F (eT I hs)).trans cE.symm

theorem ΨI_root (field : FieldPres) (m : ℕ) (gens : List (List ℕ)) (dims : List ℕ)
    (reps : List (List FMat)) (P N c : List FVec) (x y : FVec) (budget : ℕ) :
    ΨI (F := F) ⟨field, m, gens, dims, reps, rootShape, P, N, c, x, y, budget⟩ rfl =
      Ψ0 (fun i => dims.getD i 0) := by
  refine LinearEquiv.ext fun w => ?_
  simp only [ΨI, Ψ0, eT]
  rfl

/-- **The action of `h ∈ H` on `Z` is the cubic tensor action** of the three matrix
representations, in the coordinates `ΨI`. -/
theorem ΨI_L {I : QTMTInst} (hs : I.shape = rootShape)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) F) (h : I.H) (w : Fin I.D → F) :
    ΨI I hs (I.L ρ h *ᵥ w) = cubeRep (mRep (ρ 0)) (mRep (ρ 1)) (mRep (ρ 2)) h (ΨI I hs w) := by
  obtain ⟨field, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩ := I
  simp only at hs
  subst hs
  rw [ΨI_root]
  exact Ψ0_shapeMat _ field.p ρ h w

variable {p : ℕ} [Fact p.Prime]

/-- The listed insertion `κ_0(e_a ⊗ η)` in the coordinates `ΨI`. -/
theorem ΨI_insV0 {I : QTMTInst} (hs : I.shape = rootShape) (η : FVec) {a : ℕ} (ha : a < I.d 0) :
    cE (ΨI I hs (decVec (decFp p) I.D (insV I 0 a η))) =
      ins₀ ⟨a, ha⟩ (vmat (decVec (decFp p) (I.d 1 * I.d 2) η)) := by
  obtain ⟨field, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩ := I
  simp only at hs
  subst hs
  rw [ΨI_root]
  exact (congrArg (fun w => cE (Ψ0 _ w)) (decVec_insG0 _ η ha)).trans (Ψ0_ins0 _ _ _)

/-- The listed insertion `κ_1(e_a ⊗ η)` in the coordinates `ΨI`. -/
theorem ΨI_insV1 {I : QTMTInst} (hs : I.shape = rootShape) (η : FVec) {a : ℕ} (ha : a < I.d 1) :
    cE (ΨI I hs (decVec (decFp p) I.D (insV I 1 a η))) =
      ins₁ ⟨a, ha⟩ (vmat (decVec (decFp p) (I.d 0 * I.d 2) η)) := by
  obtain ⟨field, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩ := I
  simp only at hs
  subst hs
  rw [ΨI_root]
  exact (congrArg (fun w => cE (Ψ0 _ w)) (decVec_insG1 _ η ha)).trans (Ψ0_ins1 _ _ _)

/-- The listed insertion `κ_2(e_a ⊗ η)` in the coordinates `ΨI`. -/
theorem ΨI_insV2 {I : QTMTInst} (hs : I.shape = rootShape) (η : FVec) {a : ℕ} (ha : a < I.d 2) :
    cE (ΨI I hs (decVec (decFp p) I.D (insV I 2 a η))) =
      ins₂ ⟨a, ha⟩ (vmat (decVec (decFp p) (I.d 0 * I.d 1) η)) := by
  obtain ⟨field, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩ := I
  simp only at hs
  subst hs
  rw [ΨI_root]
  exact (congrArg (fun w => cE (Ψ0 _ w)) (decVec_insG2 _ η ha)).trans (Ψ0_ins2 _ _ _)

end Inst

section Pairing

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact f.1.field.p.Prime]
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
  (hρ : f.1.RepOK (decFp f.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg f k)
include hf hC hρ hirr

/-- The restriction of `ρ_i` to `D̂`. -/
noncomputable abbrev Mh (i : ℕ) :
    ↥(Dh C f ρ) →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p) :=
  (ρ i).comp (Dh C f ρ).subtype

omit hf hC hρ hirr in
theorem mem_invSub_Mh {j l : ℕ} (β : Matrix (Fin (f.1.d j)) (Fin (f.1.d l)) (ZMod f.1.field.p)) :
    β ∈ invSub (Mh (C := C) (ρ := ρ) j) (Mh (C := C) (ρ := ρ) l) ↔
      ∀ h ∈ Dh C f ρ, ρ j h * β * (ρ l h)ᵀ = β :=
  ⟨fun hβ h hh => hβ ⟨h, hh⟩, fun hβ g => hβ g.1 g.2⟩

/-- The spanning matrices of `B = (V_j ⊗ V_l)^D`: the decoded listed basis in matrix
coordinates. -/
noncomputable def bMats (j l : ℕ) :
    Set (Matrix (Fin (f.1.d j)) (Fin (f.1.d l)) (ZMod f.1.field.p)) :=
  vmat '' {w | ∃ v ∈ bSp C f.1 j l, decVec (decFp f.1.field.p) (f.1.d j * f.1.d l) v = w}

/-- **The spanning matrices of `B` span the `D̂`-invariant matrices.** -/
theorem span_bMats {j l : ℕ} (hj : j < 3) (hl : l < 3) :
    Submodule.span (ZMod f.1.field.p) (bMats (C := C) (f := f) j l) =
      invSub (Mh (C := C) (ρ := ρ) j) (Mh (C := C) (ρ := ρ) l) := by
  ext β
  rw [bMats, show (⇑(vmat (F := ZMod f.1.field.p) (a := f.1.d j) (b := f.1.d l)) ''
      {w | ∃ v ∈ bSp C f.1 j l, decVec (decFp f.1.field.p) (f.1.d j * f.1.d l) v = w}) =
      ⇑(vmat (F := ZMod f.1.field.p) (a := f.1.d j) (b := f.1.d l)).toLinearMap ''
      {w | ∃ v ∈ bSp C f.1 j l, decVec (decFp f.1.field.p) (f.1.d j * f.1.d l) v = w} from rfl,
    Submodule.span_image, mem_invSub_Mh]
  rw [show Submodule.span (ZMod f.1.field.p)
      {w | ∃ v ∈ bSp C f.1 j l, decVec (decFp f.1.field.p) (f.1.d j * f.1.d l) v = w} =
      spanVecs (decFp f.1.field.p) (f.1.d j * f.1.d l) (bSp C f.1 j l) from rfl]
  rw [Submodule.mem_map_equiv, mem_bSp_iff_Dh hf hC hρ hirr hj hl]
  refine forall₂_congr fun h _ => ?_
  rw [kron_fix_iff, LinearEquiv.apply_symm_apply]

omit hC hρ hirr in
/-- **`J(Z)` in the coordinates `ΨI` is the insertion span of the invariant pairings.** -/
theorem map_jSpan :
    (jSpan C f).map ((ΨI f.1 hf.shape).trans cE).toLinearMap =
      insSpan (bMats (C := C) (f := f) 1 2) (bMats (C := C) (f := f) 0 2)
        (bMats (C := C) (f := f) 0 1) := by
  rw [jSpan, spanVecs, Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only [jBasis, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · obtain ⟨η, hη, hv⟩ := List.mem_flatMap.1 hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      have ha' := List.mem_range.1 ha
      exact Submodule.subset_span (Or.inl (Or.inl ⟨⟨a, ha'⟩, _, ⟨_, ⟨η, hη, rfl⟩, rfl⟩,
        ΨI_insV0 hf.shape η ha'⟩))
    · obtain ⟨η, hη, hv⟩ := List.mem_flatMap.1 hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      have ha' := List.mem_range.1 ha
      exact Submodule.subset_span (Or.inl (Or.inr ⟨⟨a, ha'⟩, _, ⟨_, ⟨η, hη, rfl⟩, rfl⟩,
        ΨI_insV1 hf.shape η ha'⟩))
    · obtain ⟨η, hη, hv⟩ := List.mem_flatMap.1 hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      have ha' := List.mem_range.1 ha
      exact Submodule.subset_span (Or.inr ⟨⟨a, ha'⟩, _, ⟨_, ⟨η, hη, rfl⟩, rfl⟩,
        ΨI_insV2 hf.shape η ha'⟩)
  · rw [insSpan, Submodule.span_le]
    rintro _ ((⟨a, _, ⟨_, ⟨η, hη, rfl⟩, rfl⟩, rfl⟩ | ⟨a, _, ⟨_, ⟨η, hη, rfl⟩, rfl⟩, rfl⟩) |
      ⟨a, _, ⟨_, ⟨η, hη, rfl⟩, rfl⟩, rfl⟩)
    · refine Submodule.subset_span ⟨_, ⟨insV f.1 0 a η, ?_, rfl⟩, ΨI_insV0 hf.shape η a.2⟩
      simp only [jBasis, List.mem_append]
      exact Or.inl (Or.inl (List.mem_flatMap.2 ⟨η, hη, List.mem_map.2
        ⟨a, List.mem_range.2 a.2, rfl⟩⟩))
    · refine Submodule.subset_span ⟨_, ⟨insV f.1 1 a η, ?_, rfl⟩, ΨI_insV1 hf.shape η a.2⟩
      simp only [jBasis, List.mem_append]
      exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨η, hη, List.mem_map.2
        ⟨a, List.mem_range.2 a.2, rfl⟩⟩))
    · refine Submodule.subset_span ⟨_, ⟨insV f.1 2 a η, ?_, rfl⟩, ΨI_insV2 hf.shape η a.2⟩
      simp only [jBasis, List.mem_append]
      exact Or.inr (List.mem_flatMap.2 ⟨η, hη, List.mem_map.2
        ⟨a, List.mem_range.2 a.2, rfl⟩⟩)

/-- **`J(Z)` is the pairing submodule of the three representations of `D̂`** (`tensor:pairing-map-its-parameters`, `tensor:pairing-submodule`): in the coordinates `ΨI`, the span of `W9Deep.jBasis C` is
`J(T)` for `T = V_0 ⊗ V_1 ⊗ V_2` as a module for `D̂`. -/
theorem mem_jSpan_iff (w : Fin f.1.D → ZMod f.1.field.p) :
    w ∈ jSpan C f ↔ ΨI f.1 hf.shape w ∈
      pairingSub (mRep (Mh (C := C) (ρ := ρ) 0)) (mRep (Mh (C := C) (ρ := ρ) 1))
        (mRep (Mh (C := C) (ρ := ρ) 2)) := by
  have hmap := map_cE_pairingSub (Mh (C := C) (ρ := ρ) 0) (Mh (C := C) (ρ := ρ) 1)
    (Mh (C := C) (ρ := ρ) 2) (bMats (C := C) (f := f) 1 2) (bMats (C := C) (f := f) 0 2)
    (bMats (C := C) (f := f) 0 1) (span_bMats hf hC hρ hirr (by norm_num) (by norm_num))
    (span_bMats hf hC hρ hirr (by norm_num) (by norm_num))
    (span_bMats hf hC hρ hirr (by norm_num) (by norm_num))
  have key := map_jSpan (C := C) hf
  constructor
  · intro hw
    have h1 : cE (ΨI f.1 hf.shape w) ∈ (jSpan C f).map ((ΨI f.1 hf.shape).trans cE).toLinearMap :=
      ⟨w, hw, rfl⟩
    rw [key, ← hmap] at h1
    obtain ⟨t, ht, he⟩ := h1
    rwa [← cE.injective he]
  · intro hw
    have h1 : cE (ΨI f.1 hf.shape w) ∈ (pairingSub (mRep (Mh (C := C) (ρ := ρ) 0))
        (mRep (Mh (C := C) (ρ := ρ) 1)) (mRep (Mh (C := C) (ρ := ρ) 2))).map cE.toLinearMap :=
      ⟨_, hw, rfl⟩
    rw [hmap, ← key] at h1
    obtain ⟨w', hw', he⟩ := h1
    have : w' = w := (ΨI f.1 hf.shape).injective (cE.injective he)
    rwa [← this]

end Pairing

end GroupIso.W12Cubic
