import GroupIso.Classical.Alg.Cogen.W4.FieldRep
import GroupIso.Classical.OddWhole.ExtBase

/-!
# The field data of an instance: natural coordinates

For a valid instance of `family:representation-reduction` and a factor `i`, the listed matrices
`facMats I.gens i` have the same commutant as the image of `D` on `V_i` (`comm_facMats_iff`), and
for every classical witness this commutant is the defining field `K_i` acting by scalars through
`ψ_i⁻¹` (`witness_chyp`, from `fp_centralizer64` and `P6Ext.isClassical_of_clForm`). So `CHyp`
holds for every witness, and `CHyp.key` applies.

`natural_spec`: the field `L_i` computed by `fieldOf` is valid, and for the representation
`ρ_i = coordRep` of `D` in the coordinates `E_i`, `E_i` gives natural coordinates
(`ReprRedInst.BasicOK` with source `(i, false)`) and `ρ_i ∘ Φ` is a basic module for every
classical witness (`IsBasicRep`, with the field map `τ : L_i → K_i` and the `L_i`-basis
`ψ_i⁻¹(ξ⁻¹(e_k))` of `K_i^{n_i}`).
-/

namespace GroupIso.W4Cogen

open Matrix Module GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.MatrixGroup.W3Coords GroupIso.Classical

variable (I : ReprRedInst)

/-! ### The listed matrices and the group -/

theorem natGL_apply {i : ℕ} (hi : i < I.t) (g : I.grp) :
    I.natGL i g = (g : I.Amb) ⟨i, hi⟩ := by
  unfold ReprRedInst.natGL
  simp only [hi, ↓reduceDIte]
  rfl

/-- Every listed matrix of the factor `i` is the action of an element of `D`. -/
theorem exists_grp_of_mem_facMats (hI : I.Valid) {i : ℕ} (hi : i < I.t) {X : FMat}
    (hX : X ∈ facMats I.gens i) :
    ∃ g : I.grp, ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) =
      decMat (decFp I.p) (I.d i) (I.d i) X := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hX
  obtain ⟨j, hj, hjr⟩ := List.mem_iff_getElem.1 hr
  have hwf := hI.gens_wf r hr
  let x : I.Amb := fun k => ((Matrix.isUnit_iff_isUnit_det _).2 ((hwf.2 k k.2).2)).unit
  have hx : x ∈ I.genSet := by
    refine ⟨j, hj, fun k => ?_⟩
    rw [List.getD_eq_getElem _ _ hj, hjr]
    rfl
  refine ⟨⟨x, Subgroup.subset_closure hx⟩, ?_⟩
  rw [natGL_apply I hi]
  rfl

/-- **The listed matrices and the group have the same commutant.** -/
theorem comm_facMats_iff (hI : I.Valid) {i : ℕ} (hi : i < I.t)
    (M : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) :
    (∀ X ∈ facMats I.gens i, decMat (decFp I.p) (I.d i) (I.d i) X * M =
      M * decMat (decFp I.p) (I.d i) (I.d i) X) ↔
    ∀ g : I.grp, ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) * M =
      M * ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) := by
  constructor
  · intro hX g
    obtain ⟨x, hx⟩ := g
    rw [natGL_apply I hi]
    refine Subgroup.closure_induction (p := fun x _ => ((x ⟨i, hi⟩ : GL _ _) :
      Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) * M = M * ((x ⟨i, hi⟩ : GL _ _) : Matrix _ _ _))
      ?_ ?_ ?_ ?_ hx
    · rintro x ⟨j, hj, hxj⟩
      rw [hxj ⟨i, hi⟩]
      refine hX _ (List.mem_map.2 ⟨I.gens.getD j [], ?_, rfl⟩)
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.mul_apply, Units.val_mul]
      rw [Matrix.mul_assoc, hy, ← Matrix.mul_assoc, hx, Matrix.mul_assoc]
    · intro x _ hx
      simp only [Pi.inv_apply]
      set u := x ⟨i, hi⟩
      calc ((u⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) * M
          = ((u⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) * M * ((u * u⁻¹ : GL _ _) : Matrix _ _ _) := by
            rw [mul_inv_cancel, Units.val_one, Matrix.mul_one]
        _ = ((u⁻¹ : GL _ _) : Matrix _ _ (ZMod I.p)) * (M * (u : Matrix _ _ _)) *
              ((u⁻¹ : GL _ _) : Matrix _ _ _) := by
            rw [Units.val_mul]; simp only [Matrix.mul_assoc]
        _ = ((u⁻¹ * u : GL _ _) : Matrix _ _ (ZMod I.p)) * M * ((u⁻¹ : GL _ _) : Matrix _ _ _) := by
            rw [← hx, Units.val_mul]; simp only [Matrix.mul_assoc]
        _ = M * ((u⁻¹ : GL _ _) : Matrix _ _ _) := by
            rw [inv_mul_cancel, Units.val_one, Matrix.one_mul]
  · intro hg X hX
    obtain ⟨g, hg'⟩ := exists_grp_of_mem_facMats I hI hi hX
    rw [← hg']
    exact hg g

/-! ### Every classical witness gives the commutant hypothesis -/

/-- **The commutant hypothesis from a classical witness** (`matrix:local-structural-input-its-construction`): through
`ψ_i⁻¹`, the commutant of the listed matrices of the factor `i` is the field `K_i`, and the
action of `Φ g` on `V_i` is the natural action of `g`. -/
theorem witness_chyp [Fact I.p.Prime] (hI : I.Valid) {Fs : Fin I.t → ClFactor I.p}
    {Φ : ClProd Fs →* I.grp} (hw : I.ClassicalWitness Fs Φ) {i : ℕ} (hi : i < I.t)
    [Algebra (ZMod I.p) (Fs ⟨i, hi⟩).K] :
    ∃ e : (Fin (I.d i) → ZMod I.p) ≃ₗ[ZMod I.p] (Fin (Fs ⟨i, hi⟩).n → (Fs ⟨i, hi⟩).K),
      CHyp (facMats I.gens i) e ∧
      ∀ (g : ClProd Fs) (y : Fin (I.d i) → ZMod I.p),
        e (((I.natGL i (Φ g) : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ y) =
          ((ClProd.nat Fs ⟨i, hi⟩ g : GL _ _) : Matrix _ _ _) *ᵥ e y := by
  obtain ⟨hst, -, hsurj, ψ, hψ⟩ := hw
  let e : (Fin (I.d i) → ZMod I.p) ≃ₗ[ZMod I.p] (Fin (Fs ⟨i, hi⟩).n → (Fs ⟨i, hi⟩).K) :=
    { toFun := (ψ ⟨i, hi⟩).symm
      invFun := ψ ⟨i, hi⟩
      map_add' := map_add _
      map_smul' := fun c x => by
        rw [RingHom.id_apply]; exact ZMod.map_smul (ψ ⟨i, hi⟩).symm.toAddMonoidHom c x
      left_inv := (ψ ⟨i, hi⟩).apply_symm_apply
      right_inv := (ψ ⟨i, hi⟩).symm_apply_apply }
  have hint : ∀ (g : ClProd Fs) (y : Fin (I.d i) → ZMod I.p),
      e (((I.natGL i (Φ g) : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ y) =
        ((ClProd.nat Fs ⟨i, hi⟩ g : GL _ _) : Matrix _ _ _) *ᵥ e y := by
    intro g y
    obtain ⟨v, rfl⟩ := (ψ ⟨i, hi⟩).surjective y
    rw [natGL_apply I hi]
    change (ψ ⟨i, hi⟩).symm (_ *ᵥ ψ ⟨i, hi⟩ v) = _ *ᵥ (ψ ⟨i, hi⟩).symm (ψ ⟨i, hi⟩ v)
    rw [hψ g ⟨i, hi⟩ v, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  refine ⟨e, ⟨fun M => ?_, by have := (hst ⟨i, hi⟩).2.1; omega⟩, hint⟩
  rw [comm_facMats_iff I hI hi]
  have hT := P6Ext.isClassical_of_clForm (Fs ⟨i, hi⟩).form (hst ⟨i, hi⟩).1 (hst ⟨i, hi⟩).2
  have key := comm_iff_scalar64 (p := I.p) e (Gs := {A | ∃ g : I.grp,
      ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) = A}) hT ?_ ?_ M
  · rw [← key]
    constructor
    · rintro h A ⟨g, rfl⟩; exact h g
    · intro h g; exact h _ ⟨g, rfl⟩
  · rintro A ⟨g, rfl⟩
    obtain ⟨g', rfl⟩ := hsurj g
    exact ⟨_, (g' ⟨i, hi⟩).2, hint g'⟩
  · intro t ht
    refine ⟨_, ⟨Φ (Pi.mulSingle ⟨i, hi⟩ ⟨t, ht⟩), rfl⟩, fun y => ?_⟩
    rw [hint]
    simp [ClProd.nat]

/-! ### The natural coordinates of a factor -/

/-- The polynomial of the field of the factor `i`. -/
abbrev iPoly (i : ℕ) : List ℕ := fPoly I.p (I.d i) I.budget (facMats I.gens i)
/-- The natural dimension of the factor `i`. -/
abbrev iN (i : ℕ) : ℕ := (fKb I.p (I.d i) I.budget (facMats I.gens i)).1
/-- The coordinate matrix of the factor `i`. -/
abbrev iE (i : ℕ) : FMat := fE I.p (I.d i) I.budget (facMats I.gens i)
/-- The primitive element of the factor `i`. -/
abbrev iθ (i : ℕ) : FMat := fθ I.p (I.d i) I.budget (facMats I.gens i)

theorem pow_d_le_budget (hI : I.Valid) {i : ℕ} (hi : i < I.t) : I.p ^ I.d i ≤ I.budget := by
  refine le_trans (Nat.pow_le_pow_right hI.prime.pos ?_) hI.budget
  rw [ReprRedInst.d, List.getD_eq_getElem _ _ hi]
  exact List.le_sum_of_mem (List.getElem_mem hi)

/-- The key relation for a factor and a classical witness. -/
theorem witness_key [Fact I.p.Prime] (hI : I.Valid) {Fs : Fin I.t → ClFactor I.p}
    {Φ : ClProd Fs →* I.grp} (hw : I.ClassicalWitness Fs Φ) {i : ℕ} (hi : i < I.t) :
    letI := ZMod.algebra (Fs ⟨i, hi⟩).K I.p
    ∃ e : (Fin (I.d i) → ZMod I.p) ≃ₗ[ZMod I.p] (Fin (Fs ⟨i, hi⟩).n → (Fs ⟨i, hi⟩).K),
      CHyp (facMats I.gens i) e ∧
      (∀ (g : ClProd Fs) (y : Fin (I.d i) → ZMod I.p),
        e (((I.natGL i (Φ g) : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ y) =
          ((ClProd.nat Fs ⟨i, hi⟩ g : GL _ _) : Matrix _ _ _) *ᵥ e y) ∧
      (coordField I.p (iPoly I i)).Valid ∧ iN I i = (Fs ⟨i, hi⟩).n ∧
      I.d i = iN I i * (coordField I.p (iPoly I i)).deg ∧
      IsUnit (decMat (decFp I.p) (I.d i) (I.d i)
        (colsMatR (I.d i) (fKb I.p (I.d i) I.budget (facMats I.gens i)).2)) ∧
      ∃ (ℓ : (Fs ⟨i, hi⟩).K) (τ : (coordField I.p (iPoly I i)).K →ₐ[ZMod I.p] (Fs ⟨i, hi⟩).K)
        (b : Fin (iN I i) → (Fin (I.d i) → ZMod I.p)),
        decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) = scalM e ℓ ∧
        τ (AdjoinRoot.root (coordField I.p (iPoly I i)).toPoly) = ℓ ∧
        LinearIndependent (Fs ⟨i, hi⟩).K (fun j => e (b j)) ∧
        ∀ y, ∑ j, τ (presCoord (coordField I.p (iPoly I i)) (iN I i) (iE I i) y j) • e (b j) =
          e y := by
  let _ : Algebra (ZMod I.p) (Fs ⟨i, hi⟩).K := ZMod.algebra (Fs ⟨i, hi⟩).K I.p
  obtain ⟨e, hC, hint⟩ := witness_chyp I hI hw hi
  obtain ⟨hV, hn, hd, hU, ℓ, τ, b, hθ, hτ, hbind, hkey⟩ := hC.key (pow_d_le_budget I hI hi)
  exact ⟨e, hC, hint, hV, hn, hd, hU, ℓ, τ, b, hθ, hτ, hbind, hkey⟩

/-- **The field of a factor is a valid presented field.** -/
theorem field_valid [Fact I.p.Prime] (hI : I.Valid) {i : ℕ} (hi : i < I.t) :
    (coordField I.p (iPoly I i)).Valid := by
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  obtain ⟨-, -, -, hV, -⟩ := witness_key I hI hw hi
  exact hV

/-- **The coordinates of a factor are bijective, and `θ` acts as the root.** -/
theorem coordOK [Fact I.p.Prime] (hI : I.Valid) {i : ℕ} (hi : i < I.t)
    [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] :
    CoordOK (p := I.p) (iPoly I i) (iN I i) (I.d i) (iE I i) (iθ I i) := by
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  let _ : Algebra (ZMod I.p) (Fs ⟨i, hi⟩).K := ZMod.algebra (Fs ⟨i, hi⟩).K I.p
  obtain ⟨e, -, -, -, -, -, -, ℓ, τ, b, hθ, hτ, hbind, hkey⟩ := witness_key I hI hw hi
  exact ⟨presCoord_bijective hbind hkey, presCoord_theta hbind hkey hθ hτ⟩

/-- **The primitive element commutes with the action of `D`.** -/
theorem theta_comm [Fact I.p.Prime] (hI : I.Valid) {i : ℕ} (hi : i < I.t) (g : I.grp) :
    ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) * decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) =
      decMat (decFp I.p) (I.d i) (I.d i) (iθ I i) * ((I.natGL i g : GL _ _) : Matrix _ _ _) := by
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  let _ : Algebra (ZMod I.p) (Fs ⟨i, hi⟩).K := ZMod.algebra (Fs ⟨i, hi⟩).K I.p
  obtain ⟨e, hC, -, -, -, -, -, ℓ, -, -, hθ, -⟩ := witness_key I hI hw hi
  have h := (hC.comm _).2 ⟨ℓ, hθ⟩
  rw [comm_facMats_iff I hI hi] at h
  exact h g

/-- **The representation `ρ_i`** of `D` in the natural coordinates of the factor `i`. -/
noncomputable def natRep [Fact I.p.Prime] (hI : I.Valid) {i : ℕ} (hi : i < I.t)
    [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] :
    I.grp →* GL (Fin (iN I i)) (coordField I.p (iPoly I i)).K :=
  (coordOK I hI hi).coordRep (I.natGL i) (theta_comm I hI hi)

theorem natRep_mulVec [Fact I.p.Prime] (hI : I.Valid) {i : ℕ} (hi : i < I.t)
    [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] (g : I.grp)
    (y : Fin (I.d i) → ZMod I.p) :
    ((natRep I hI hi g : GL _ _) : Matrix _ _ _) *ᵥ
        presCoord (coordField I.p (iPoly I i)) (iN I i) (iE I i) y =
      presCoord (coordField I.p (iPoly I i)) (iN I i) (iE I i)
        ((I.natGL i g : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) *ᵥ y) :=
  (coordOK I hI hi).coordRep_mulVec _ _ g y

/-- **`E_i` gives natural coordinates** (`BasicOK` with source `(i, false)`). -/
theorem basicOK_nat [Fact I.p.Prime] (hI : I.Valid) {i : ℕ} (hi : i < I.t)
    [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] :
    I.BasicOK (coordField I.p (iPoly I i)) (iN I i) (some (i, false)) (iE I i)
      (natRep I hI hi) :=
  ⟨hi, (coordOK I hI hi).bij, fun g v => (natRep_mulVec I hI hi g v).symm⟩

/-- **`ρ_i` is a basic module for every classical witness** (`IsBasicRep`): restriction of scalars
along `τ : L_i → K_i` of the natural module, in the `L_i`-basis `ψ_i⁻¹(ξ⁻¹(e_k))`. -/
theorem isBasicRep_nat [Fact I.p.Prime] (hI : I.Valid) {i : ℕ} (hi : i < I.t)
    [Fact (Irreducible (coordField I.p (iPoly I i)).toPoly)] (Fs : Fin I.t → ClFactor I.p)
    (Φ : ClProd Fs →* I.grp) (hw : I.ClassicalWitness Fs Φ) :
    IsBasicRep Fs ((natRep I hI hi).comp Φ) := by
  let _ : Algebra (ZMod I.p) (Fs ⟨i, hi⟩).K := ZMod.algebra (Fs ⟨i, hi⟩).K I.p
  obtain ⟨e, -, hint, -, -, -, -, ℓ, τ, b, -, -, hbind, hkey⟩ := witness_key I hI hw hi
  set L := (coordField I.p (iPoly I i)).K
  set K := (Fs ⟨i, hi⟩).K
  set ξ := presCoord (coordField I.p (iPoly I i)) (iN I i) (iE I i)
  let _ : Module L (Fin (Fs ⟨i, hi⟩).n → K) := Module.compHom _ (τ : L →+* K)
  have hsm : ∀ (a : L) (x : Fin (Fs ⟨i, hi⟩).n → K), a • x = τ a • x := fun _ _ => rfl
  have hbij := (coordOK I hI hi).bij
  let ζ : (Fin (iN I i) → L) ≃ₗ[L] (Fin (Fs ⟨i, hi⟩).n → K) :=
    { toFun := fun c => ∑ j, τ (c j) • e (b j)
      invFun := fun x => ξ (e.symm x)
      map_add' := fun c c' => by
        simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, hsm, Finset.smul_sum,
          smul_smul]
      left_inv := fun c => coeff_unique (τ := τ) hbind (by rw [hkey, LinearEquiv.apply_symm_apply])
      right_inv := fun x => by
        simp only
        rw [hkey, LinearEquiv.apply_symm_apply] }
  have hζ : ∀ y, ζ (ξ y) = e y := hkey
  refine Or.inr ⟨⟨i, hi⟩, (τ : L →+* K), 0, false, (Pi.basisFun L (Fin (iN I i))).map ζ,
    fun g c => ?_⟩
  have hsum : ∀ c : Fin (iN I i) → L,
      ∑ k, c k • ((Pi.basisFun L (Fin (iN I i))).map ζ) k = ζ c := by
    intro c
    simp only [Basis.map_apply, Pi.basisFun_apply, ← map_smul, ← map_sum]
    congr 1
    conv_rhs => rw [pi_eq_sum_univ c]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [hsum, hsum]
  obtain ⟨y, rfl⟩ := hbij.2 c
  rw [MonoidHom.comp_apply, natRep_mulVec, hζ, hζ, hint]
  congr 1
  rw [twistDualHom]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ext a b'
  simp [twistHom, iterateFrobenius_zero]

end GroupIso.W4Cogen
