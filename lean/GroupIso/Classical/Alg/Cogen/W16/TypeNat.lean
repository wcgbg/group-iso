import GroupIso.Classical.Alg.Cogen.W16.TypeCore
import GroupIso.Classical.Alg.Cogen.W4.FieldInst
import GroupIso.MatrixGroup.LC.CoordsAlg
import GroupIso.MatrixGroup.LC.LinkDec
import GroupIso.MatrixGroup.W5MG.FormPolyTime

/-!
# The classical type of a factor: the natural matrices

A helper for `W14Cogen.factorEnvCover_alg` (`matrix:local-structural-input-its-construction`, `family:binary-target-models`), namespace
`GroupIso.W16Cogen`. For a factor `i` of a valid instance of `family:representation-reduction`,
`W3Coords.natCoords` on the listed matrices of the factor computes the field `L_i`, the natural
dimension and the natural matrices of the listed generators, in the coordinates of the field data
(`W4Cogen.natRep`; `fieldOf` and `natCoords` share the field and the greedy basis). For every
classical witness `(Fs, Φ)` the natural matrices generate a classical group of the type of the
factor `Fs i`: through the field map `τ : L_i → K_i` and the basis `ψ_i⁻¹(ξ⁻¹(e_k))`
(`W4Cogen.witness_key`), the generated group is the derived group of `Fs i` transported by a field
isomorphism and a conjugation (`clTyped_map`).

* `range_typed`: the transport, for a representation related to the natural representation by a
  field isomorphism and a basis.
* `natRep_typed`: the image of `D` in the natural coordinates of a factor has the type of the
  factor, for every classical witness.
* `genGroup_natC`: the natural matrices computed by `natCoords` generate that image.
* `natC_type`: hence the type test `W5MG.formAlg` on `natCoords` returns the type of the factor.
-/

namespace GroupIso.W16Cogen

open Matrix Module GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg GroupIso.MatrixGroup.W3Coords
  GroupIso.Classical GroupIso.W4Cogen GroupIso.Deg2

/-! ### The transport along a field isomorphism and a basis -/

section General

variable {G : Type*} [Group G] {L K : Type} [Field L] [Field K]

/-- **The type of a representation related to a derived classical group by a field isomorphism
and a basis.** If `τ : L → K` is a field isomorphism, `bv` a `K`-basis of `K^{n₀}` (`n₀ = N`) and
`Σ_j τ((ρ(g) c)_j) bv_j = ψ(g) Σ_j τ(c_j) bv_j`, where `ψ` maps onto the derived group of a valid
classical form `F₀`, then the image of `ρ` is a classical group of the type of `F₀`. -/
theorem range_typed {N n₀ : ℕ} (hn : N = n₀) (F₀ : ClForm K n₀) (hV : F₀.Valid)
    (ρ : G →* GL (Fin N) L) (ψ : G →* GL (Fin n₀) K) (hψ : ψ.range = F₀.derived)
    (τ : L →+* K) (hτ : Function.Bijective τ) (bv : Fin N → Fin n₀ → K)
    (hbind : LinearIndependent K bv)
    (hrel : ∀ g (c : Fin N → L), ∑ j, τ ((((ρ g : GL _ _) : Matrix _ _ L) *ᵥ c) j) • bv j =
      ((ψ g : GL _ _) : Matrix _ _ K) *ᵥ ∑ j, τ (c j) • bv j) :
    ClTyped (clKind F₀) ρ.range := by
  subst hn
  let τe : L ≃+* K := RingEquiv.ofBijective τ hτ
  let σ : K ≃+* L := τe.symm
  have hστ : ∀ c, σ (τ c) = c := fun c => τe.symm_apply_apply c
  have hτσ : ∀ c, τ (σ c) = c := fun c => τe.apply_symm_apply c
  let B : Matrix (Fin N) (Fin N) K := Matrix.of fun r j => bv j r
  have hBmul : ∀ c : Fin N → K, B *ᵥ c = ∑ j, c j • bv j := by
    intro c
    funext r
    simp [B, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hBu : IsUnit B := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun c c' hc => ?_
    rw [hBmul, hBmul] at hc
    have := Fintype.linearIndependent_iff.1 hbind (c - c') (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hc, sub_self])
    funext j
    exact sub_eq_zero.1 (this j)
  -- `B τ(ρ g) = ψ(g) B`
  have hmat : ∀ g, B * ((ρ g : GL (Fin N) L) : Matrix (Fin N) (Fin N) L).map τ =
      ((ψ g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) * B := by
    intro g
    refine mat_ext_mulVec' fun v => ?_
    have h := hrel g fun j => σ (v j)
    have hv : (fun j => τ (σ (v j))) = v := funext fun j => hτσ _
    have hl : (fun j => τ ((((ρ g : GL (Fin N) L) : Matrix (Fin N) (Fin N) L) *ᵥ
        fun j => σ (v j)) j)) =
        ((ρ g : GL (Fin N) L) : Matrix (Fin N) (Fin N) L).map τ *ᵥ v := by
      funext j
      rw [RingHom.map_mulVec]
      congr 1
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hl, hBmul, hBmul, h]
    simp only [hτσ]
  -- the unit `σ(B)`
  let Bu : GL (Fin N) K := hBu.unit
  let Bσ : GL (Fin N) L := Units.map (RingEquiv.mapMatrix σ :
    Matrix (Fin N) (Fin N) K ≃+* Matrix (Fin N) (Fin N) L).toMonoidHom Bu
  let f : GL (Fin N) K →* GL (Fin N) L := (MulAut.conj Bσ⁻¹).toMonoidHom.comp
    (Units.map (RingEquiv.mapMatrix σ :
      Matrix (Fin N) (Fin N) K ≃+* Matrix (Fin N) (Fin N) L).toMonoidHom)
  have hρ : ρ = f.comp ψ := by
    ext1 g
    have h1 : Bσ * ρ g = Units.map (RingEquiv.mapMatrix σ :
        Matrix (Fin N) (Fin N) K ≃+* Matrix (Fin N) (Fin N) L).toMonoidHom (ψ g) * Bσ := by
      refine Units.ext ?_
      have h2 := congrArg (fun M : Matrix (Fin N) (Fin N) K => M.map σ) (hmat g)
      simp only [Matrix.map_mul] at h2
      have h3 : (((ρ g : GL (Fin N) L) : Matrix (Fin N) (Fin N) L).map τ).map σ =
          ((ρ g : GL (Fin N) L) : Matrix (Fin N) (Fin N) L) := by
        ext i j; simp [hστ]
      rw [h3] at h2
      simpa [Bσ, Bu] using h2
    change ρ g = Bσ⁻¹ * _ * Bσ⁻¹⁻¹
    rw [inv_inv, mul_assoc, ← h1, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hρ, MonoidHom.range_comp, hψ]
  exact clTyped_map σ Bσ⁻¹ (clTyped_derived F₀ hV)

end General

/-! ### The image of `D` in the natural coordinates of a factor -/

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- **The image of `D` in the natural coordinates of a factor has the type of the factor**, for
every classical witness (`range_typed` with the field map and the basis of
`W4Cogen.witness_key`). -/
theorem natRep_typed (hI : I.Valid) {i : ℕ} (hi : i < I.t)
    [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] {Fs : Fin I.t → ClFactor I.p}
    {Φ : ClProd Fs →* I.grp} (hw : I.ClassicalWitness Fs Φ) :
    ClTyped (clKind (Fs ⟨i, hi⟩).form) (natRep I hI hi).range := by
  let _ : Algebra (ZMod I.p) (Fs ⟨i, hi⟩).K := ZMod.algebra (Fs ⟨i, hi⟩).K I.p
  obtain ⟨e, -, hint, hV, hn, hd, -, ℓ, τ, b, -, -, hbind, hkey⟩ := witness_key I hI hw hi
  have hst := hw.1 ⟨i, hi⟩
  have hsurj := hw.2.2.1
  have hbij := (coordOK I hI hi).bij
  -- `τ` is bijective
  have hτbij : Function.Bijective τ := by
    have hτinj : Function.Injective τ := RingHom.injective τ.toRingHom
    have : Finite (coordField I.p (iPoly I i)).K := R2.finite_K hV
    have : Module.Finite (ZMod I.p) (coordField I.p (iPoly I i)).K :=
      Module.Finite.of_basis (FqLA.powBasis hV)
    refine hτinj.bijective_of_nat_card_le ?_
    have hfin := e.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at hfin
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hfin
    have hdeg : (coordField I.p (iPoly I i)).deg = finrank (ZMod I.p) (Fs ⟨i, hi⟩).K := by
      have hn0 : 0 < (Fs ⟨i, hi⟩).n := by have := hst.2.1; omega
      rw [hd, hn] at hfin
      exact Nat.eq_of_mul_eq_mul_left hn0 hfin
    have : Fintype (coordField I.p (iPoly I i)).K := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod I.p) (V := (Fs ⟨i, hi⟩).K),
      Module.card_eq_pow_finrank (K := ZMod I.p) (V := (coordField I.p (iPoly I i)).K), ZMod.card,
      Module.finrank_eq_card_basis (FqLA.powBasis hV), Fintype.card_fin, ← hdeg]
  have hψ : (ClProd.nat Fs ⟨i, hi⟩).range = (Fs ⟨i, hi⟩).form.derived := by
    ext t
    constructor
    · rintro ⟨g, rfl⟩
      exact (g ⟨i, hi⟩).2
    · intro ht
      exact ⟨Pi.mulSingle ⟨i, hi⟩ ⟨t, ht⟩, by simp [ClProd.nat]⟩
  have hrange : ((natRep I hI hi).comp Φ).range = (natRep I hI hi).range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 hsurj, ← MonoidHom.range_eq_map]
  rw [← hrange]
  refine range_typed hn (Fs ⟨i, hi⟩).form hst.1 _ (ClProd.nat Fs ⟨i, hi⟩) hψ
    (τ : (coordField I.p (iPoly I i)).K →+* (Fs ⟨i, hi⟩).K) hτbij (fun j => e (b j)) hbind
    fun g c => ?_
  obtain ⟨y, rfl⟩ := hbij.2 c
  have h1 := natRep_mulVec I hI hi (Φ g) y
  simp only [MonoidHom.comp_apply]
  rw [h1]
  change ∑ j, τ (presCoord _ _ _ _ j) • e (b j) = _ *ᵥ ∑ j, τ (presCoord _ _ _ y j) • e (b j)
  rw [hkey, hkey, hint]

/-! ### The natural matrices computed by `natCoords` -/

/-- The natural coordinates `ξ` of `natCoords` for the factor `i`. -/
abbrev natXi (i : ℕ) : FMat :=
  xiOf I.p (I.d i) (fCb I.p (I.d i) (facMats I.gens i)).length (iN I i)
    (fKb I.p (I.d i) I.budget (facMats I.gens i)).2

/-- The natural matrices of `natCoords` for the factor `i`. -/
abbrev natMats (i : ℕ) : List FMat :=
  (facMats I.gens i).map (LCLink.natMat ⟨I.p, iPoly I i⟩ (iN I i) (I.d i) (natXi I i))

omit [Fact I.p.Prime] in
/-- `natCoords` on the listed matrices of a factor: the field of the field data, its natural
dimension, `ξ` and the natural matrices. -/
theorem natCoords_facMats (i : ℕ) :
    natCoords I.p (I.d i) I.budget (facMats I.gens i) =
      (iPoly I i, iN I i, natXi I i, natMats I i) := rfl

/-- The entries of a well-formed matrix over `F_p` have at most one coefficient. -/
theorem entry_len_le {p n m : ℕ} {X : FMat} (h : WellFormedMat p 1 n m X) (i j : ℕ) :
    ((X.getD i []).getD j []).length ≤ 1 := by
  rcases lt_or_ge i X.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]
    have hr := h.2 _ (List.getElem_mem hi)
    rcases lt_or_ge j X[i].length with hj | hj
    · rw [List.getD_eq_getElem _ _ hj]
      exact (hr.2 _ (List.getElem_mem hj)).1.le
    · rw [List.getD_eq_default _ _ hj]
      simp
  · rw [List.getD_eq_default _ _ hi]
    simp

omit [Fact I.p.Prime] in
/-- The listed matrices of a factor are well formed over `F_p`. -/
theorem facMats_wf (hI : I.Valid) {i : ℕ} (hi : i < I.t) {X : FMat}
    (hX : X ∈ facMats I.gens i) : WellFormedMat I.p 1 (I.d i) (I.d i) X := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hX
  exact ((hI.gens_wf r hr).2 i hi).1

/-- **A natural matrix of `natCoords` is the action of an element in the natural coordinates.** -/
theorem natMat_eq (hI : I.Valid) {i : ℕ} (hi : i < I.t)
    [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] {X : FMat}
    (hX : X ∈ facMats I.gens i) (g : I.grp)
    (hg : ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) =
      decMat (decFp I.p) (I.d i) (I.d i) X) :
    decMat (coordField I.p (iPoly I i)).dec (iN I i) (iN I i)
        (LCLink.natMat ⟨I.p, iPoly I i⟩ (iN I i) (I.d i) (natXi I i) X) =
      ((natRep I hI hi g : GL _ _) : Matrix _ _ _) := by
  have hV := field_valid I hI hi
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  let _ : Algebra (ZMod I.p) (Fs ⟨i, hi⟩).K := ZMod.algebra (Fs ⟨i, hi⟩).K I.p
  obtain ⟨-, -, -, -, -, hd, -⟩ := witness_key I hI hw hi
  have hpc : ∀ y, presCoord (coordField I.p (iPoly I i)) (iN I i) (iE I i) y =
      coordMap (p := I.p) (iPoly I i) (iN I i) (I.d i) (natXi I i) y :=
    presCoord_eq_coordMap (iPoly I i) (iN I i) (I.d i) _ _ (deg_polyOf _ _ _ _)
      (hd.trans (congrArg _ (deg_polyOf _ _ _ _)))
  have hbij := (coordOK I hI hi).bij
  refine LCLink.natMat_spec hV (entry_len_le (facMats_wf I hI hi hX)) ?_ fun y => ?_
  · intro c
    obtain ⟨y, hy⟩ := hbij.2 c
    exact ⟨y, by rw [← hpc]; exact hy⟩
  · rw [← hpc, ← hpc, natRep_mulVec, hg]

/-- **The natural matrices of `natCoords` are invertible.** -/
theorem natMats_unit (hI : I.Valid) {i : ℕ} (hi : i < I.t)
    [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] :
    ∀ M ∈ natMats I i,
      IsUnit (decMat (coordField I.p (iPoly I i)).dec (iN I i) (iN I i) M).det := by
  intro M hM
  obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hM
  obtain ⟨g, hg⟩ := exists_grp_of_mem_facMats I hI hi hX
  rw [natMat_eq I hI hi hX g hg]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (natRep I hI hi g).isUnit

/-- **The natural matrices of `natCoords` generate the image of `D` in the natural coordinates.** -/
theorem genGroup_natC (hI : I.Valid) {i : ℕ} (hi : i < I.t)
    [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] :
    W5MG.genGroup (coordField I.p (iPoly I i)) (iN I i) (natMats I i) = (natRep I hI hi).range := by
  apply le_antisymm
  · rw [W5MG.genGroup, Subgroup.closure_le]
    rintro x ⟨M, hM, hMx⟩
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hM
    obtain ⟨g, hg⟩ := exists_grp_of_mem_facMats I hI hi hX
    refine ⟨g, Units.ext ?_⟩
    rw [← hMx, natMat_eq I hI hi hX g hg]
  · have htop : (⊤ : Subgroup I.grp) =
        Subgroup.closure (((↑) : I.grp → I.Amb) ⁻¹' I.genSet) :=
      Subgroup.closure_closure_coe_preimage.symm
    rw [MonoidHom.range_eq_map, htop, MonoidHom.map_closure, W5MG.genGroup]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨j, hj, hgj⟩ := hg
    have hX : (I.gens.getD j []).getD i [] ∈ facMats I.gens i := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩
    refine ⟨_, List.mem_map.2 ⟨_, hX, rfl⟩, ?_⟩
    rw [natMat_eq I hI hi hX g ?_]
    rw [W4Cogen.natGL_apply I hi]
    exact hgj ⟨i, hi⟩

/-- **The type test on the natural matrices of a factor returns the type of the factor**, for
every classical witness (`matrix:local-structural-input-its-construction`): `W5MG.formAlg` on the output of `natCoords` for the
listed matrices of the factor. -/
theorem natC_type (hI : I.Valid) {i : ℕ} (hi : i < I.t) {Fs : Fin I.t → ClFactor I.p}
    {Φ : ClProd Fs →* I.grp} (hw : I.ClassicalWitness Fs Φ) :
    (W5MG.formAlg (I.p, some (natCoords I.p (I.d i) I.budget (facMats I.gens i)))).1 =
      ClassicalType.equivBool (clKind (Fs ⟨i, hi⟩).form) := by
  have hV := field_valid I hI hi
  have : Fact (Irreducible (coordField I.p (iPoly I i)).toPoly) := ⟨hV.irreducible⟩
  have : Fact (coordField I.p (iPoly I i)).p.Prime := ⟨hV.prime⟩
  let _ : Algebra (ZMod I.p) (Fs ⟨i, hi⟩).K := ZMod.algebra (Fs ⟨i, hi⟩).K I.p
  obtain ⟨-, -, -, -, hn, -⟩ := witness_key I hI hw hi
  have h64 : 64 ≤ iN I i := by rw [hn]; exact (hw.1 ⟨i, hi⟩).2.1
  rw [natCoords_facMats, W5MG.formAlg_some]
  refine formCore_type hV (natMats_unit I hI hi) h64 ?_
  rw [genGroup_natC I hI hi]
  exact natRep_typed I hI hi hw

end GroupIso.W16Cogen
