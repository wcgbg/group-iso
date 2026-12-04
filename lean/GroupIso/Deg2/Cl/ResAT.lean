import GroupIso.Deg2.Cl.ResAffine
import GroupIso.MTC.Instances

/-!
# Step C5: tools for the residual instance of `prop:affine-transporter-flag`

* `hom_eq_of_gens`: homomorphisms from a permutation group given by generators agree when they
  agree on the generators.
* `decMat_tyMat`: the matrix of `U_λ` computed from the matrices of the natural modules is the
  matrix of `ρ_{U_λ}` (natural module, dual, or trivial line).
* `crdL_eq`: the computed coordinates of a vector of `ker π` are its coordinates.
* `primeDec`: the prime field presented by `X` decodes through `F_p → F_p[X]/(X)`.
* well-formedness of the listed data.
-/

namespace GroupIso.Deg2.Cl

open Matrix GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3 GroupIso.Classical

/-- Two homomorphisms from `⟨gens⟩ ≤ Sym(m)` that agree on the listed generators are equal. -/
theorem hom_eq_of_gens {m : ℕ} {gens : List (List ℕ)} {M : Type*} [Monoid M]
    (f g : genGroup m gens →* M)
    (h : ∀ (j : ℕ) (hj : j < gens.length) (σ : Equiv.Perm (Fin m)) (hσ : PermRep m gens[j] σ),
      f ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
        g ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) : f = g := by
  ext ⟨σ, hσ⟩
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact h j hj x hxl
  | one => exact (map_one f).trans (map_one g).symm
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, (genGroup m gens).mul_mem hx hy⟩ : genGroup m gens) = ⟨x, hx⟩ * ⟨y, hy⟩ :=
      rfl
    rw [e, map_mul, map_mul, ihx, ihy]
  | inv x hx ih =>
    have e : (⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ : genGroup m gens) = ⟨x, hx⟩⁻¹ := rfl
    rw [e]
    have h1 : f ⟨x, hx⟩⁻¹ * f ⟨x, hx⟩ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : g ⟨x, hx⟩⁻¹ * g ⟨x, hx⟩ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h3 : g ⟨x, hx⟩ * g ⟨x, hx⟩⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc f ⟨x, hx⟩⁻¹ = f ⟨x, hx⟩⁻¹ * (g ⟨x, hx⟩ * g ⟨x, hx⟩⁻¹) := by rw [h3, mul_one]
      _ = (f ⟨x, hx⟩⁻¹ * f ⟨x, hx⟩) * g ⟨x, hx⟩⁻¹ := by rw [ih, mul_assoc]
      _ = g ⟨x, hx⟩⁻¹ := by rw [h1, one_mul]

/-! ### The matrices of the kernel summand types -/

section TyMat

variable {I : ReprRedInst} [Fact I.p.Prime]

theorem decMat_tyMat (Ms : List FMat) (g : I.grp)
    (hMs : ∀ i < I.dims.length,
      decMat (decFp I.p) (I.dims.getD i 0) (I.dims.getD i 0) (Ms.getD i []) =
        ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)))
    (u : Option (ℕ × Bool)) :
    decMat (decFp I.p) (kU I.dims u) (kU I.dims u) (tyMat I.p I.dims Ms u) =
      ((I.kerTypeRep u g : GL _ _) : Matrix (Fin (I.udim u)) (Fin (I.udim u)) (ZMod I.p)) := by
  rcases u with _ | ⟨i, dual⟩
  · show decMat (decFp I.p) 1 1 [[[1]]] = ((1 : GL (Fin 1) (ZMod I.p)) : Matrix _ _ _)
    ext a b
    fin_cases a; fin_cases b
    simp [decMat, decFp]
  · by_cases hi : i < I.dims.length
    · have h := hMs i hi
      cases dual with
      | false =>
        simp only [tyMat, Option.elim, Bool.false_eq_true, ↓reduceIte, ReprRedInst.kerTypeRep]
        exact h
      | true =>
        simp only [tyMat, Option.elim, ↓reduceIte, ReprRedInst.kerTypeRep, MonoidHom.coe_comp,
          Function.comp_apply]
        show decMat (decFp I.p) (I.dims.getD i 0) (I.dims.getD i 0)
          (trP (I.dims.getD i 0) (matInvP I.p (I.dims.getD i 0) (Ms.getD i []))) = _
        rw [decMat_trP, decMat_matInvP _ _ (B := (((I.natGL i g)⁻¹ : GL _ _) : Matrix _ _ _))
          (by rw [h, ← Units.val_mul, mul_inv_cancel, Units.val_one]), h]
        simp only [dualHomR, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.coe_units_inv]
    · have h0 : I.dims.getD i 0 = 0 := List.getD_eq_default _ _ (by omega)
      ext a
      exact (Fin.cast (show kU I.dims (some (i, dual)) = 0 from h0) a).elim0

end TyMat

/-! ### The prime field presented by `X` -/

section PrimeDec

variable (p : ℕ)

/-- The embedding `F_p → F_p[X]/(X)`. -/
noncomputable abbrev φP : ZMod p →+* (FieldPres.prime p).K := AdjoinRoot.of _

theorem primeDec (e : FElt) : (FieldPres.prime p).dec e = φP p (decFp p e) :=
  MTC.primePres_dec p e

theorem φP_injective [Fact p.Prime] : Function.Injective (φP p) := by
  have : Nontrivial (FieldPres.prime p).K := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h' : MTC.toFp p (0 : (⟨p, [0, 1]⟩ : FieldPres).K) =
        MTC.toFp p (1 : (⟨p, [0, 1]⟩ : FieldPres).K) := congrArg (MTC.toFp p) h
    rw [map_zero, map_one] at h'
    exact zero_ne_one h'
  exact (φP p).injective

theorem primeDecVec (n : ℕ) (v : FVec) :
    decVec (FieldPres.prime p).dec n v = fun i => φP p (decVec (decFp p) n v i) := by
  funext i; exact primeDec p _

theorem primeDecMat (n m : ℕ) (A : FMat) :
    decMat (FieldPres.prime p).dec n m A = (decMat (decFp p) n m A).map (φP p) := by
  ext i j; exact primeDec p _

theorem prime_deg : (FieldPres.prime p).deg = 1 := rfl

instance primeFact [h : Fact p.Prime] : Fact (FieldPres.prime p).p.Prime := h

instance primeIrred [Fact p.Prime] : Fact (Irreducible (FieldPres.prime p).toPoly) :=
  ⟨(MTC.primePres_valid Fact.out).irreducible⟩

end PrimeDec

/-! ### Coordinates -/

section Crd

variable (J : QTMTInst) (o : ReprRedOut) [Fact J.field.p.Prime]

omit [Fact J.field.p.Prime] in
theorem length_kerCols : (kerCols J.dims o.ker o.modI.dim).length = D1 J o := by
  rw [kerCols, length_flatMap_range (kcBlock J.dims o.ker o.modI.dim)
    (fun e => kN J.dims (o.ker.getD e ks0)) (fun e => by simp [kcBlock])]
  have h := kOff_eq J.dims o.ker o.ker.length
  rw [kOff, List.take_length] at h
  rw [D1, kDim, h, boff]
  exact Finset.sum_congr rfl fun i _ => (nn_nK J.dims o.ker i).symm

omit [Fact J.field.p.Prime] in
/-- The combination of the listed columns, indexed by `Fin (length)`. -/
theorem colMat_kerCols (w : Fin (kerCols J.dims o.ker o.modI.dim).length → ZMod J.field.p) :
    GroupIsoSec.CohomAlg3.colMat o.modI.dim (kerCols J.dims o.ker o.modI.dim) *ᵥ w =
      embZ J o (fun c => w (Fin.cast (length_kerCols J o).symm c)) := by
  rw [← embZ_sum]
  funext r
  simp only [mulVec, dotProduct, GroupIsoSec.CohomAlg3.colMat, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (finCongr (length_kerCols J o).symm)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm]
  rfl

/-- **The computed coordinates.** If `y ≡ embZ z` modulo the denominator of `I`, then `crdL`
returns `z`. -/
theorem crdL_eq (hinj : ∀ z, embZ J o z ∈ (toRR J).denOf o.modI → z = 0) {y : FVec}
    {z : Fin (D1 J o) → ZMod J.field.p}
    (hz : decVec (decFp J.field.p) o.modI.dim y - embZ J o z ∈ (toRR J).denOf o.modI) :
    decVec (decFp J.field.p) (D1 J o)
      (crdL J.field.p o.modI.dim (D1 J o) (kerCols J.dims o.ker o.modI.dim) o.modI.B y) = z := by
  set Zc := kerCols J.dims o.ker o.modI.dim
  set B := o.modI.B
  set Mzp : FMat := GroupIsoSec.CohomAlg3.repMat o.modI.dim (Zc.length + B.length) (Zc ++ B)
  have hB : decVec (decFp J.field.p) o.modI.dim y - embZ J o z ∈
      LinearMap.range (GroupIsoSec.CohomAlg3.colMat (p := J.field.p) o.modI.dim B).mulVecLin := by
    rw [← GroupIsoSec.CohomAlg3.spanVecs_eq_range]; exact hz
  obtain ⟨t, ht⟩ := hB
  have hex : ∃ x, decMat (decFp J.field.p) o.modI.dim (Zc.length + B.length) Mzp *ᵥ x =
      decVec (decFp J.field.p) o.modI.dim y := by
    refine ⟨Fin.append (fun c => z (Fin.cast (length_kerCols J o) c)) t, ?_⟩
    rw [GroupIsoSec.CohomAlg3.mulVec_repMat]
    have h1 : (fun c => Fin.append (fun c => z (Fin.cast (length_kerCols J o) c)) t
        (Fin.castAdd B.length c)) = fun c => z (Fin.cast (length_kerCols J o) c) :=
      funext fun c => Fin.append_left _ t c
    have h2 : (fun c => Fin.append (fun c => z (Fin.cast (length_kerCols J o) c)) t
        (Fin.natAdd Zc.length c)) = t := funext fun c => Fin.append_right _ t c
    rw [h1, h2, colMat_kerCols]
    simp only [Matrix.mulVecLin_apply] at ht
    rw [ht]
    have : (fun c => z (Fin.cast (length_kerCols J o) (Fin.cast (length_kerCols J o).symm c))) = z :=
      funext fun c => by simp
    rw [this]
    abel
  rcases hs : FpLA.solve J.field.p o.modI.dim (Zc.length + B.length) Mzp y with _ | x
  · exact absurd hex ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
  · have hx := (FpLA.solve_some hs).1
    rw [GroupIsoSec.CohomAlg3.mulVec_repMat, colMat_kerCols] at hx
    set z' : Fin (D1 J o) → ZMod J.field.p := fun c =>
      decVec (decFp J.field.p) (Zc.length + B.length) x
        (Fin.castAdd B.length (Fin.cast (length_kerCols J o).symm c))
    have hcrd : decVec (decFp J.field.p) (D1 J o)
        (crdL J.field.p o.modI.dim (D1 J o) Zc B y) = z' := by
      funext i
      simp only [crdL, decVec]
      rw [getD_map_range _ _ i.2, hs, Option.getD_some, decFp_singleton, cast_md]
      rfl
    rw [hcrd]
    have hdiff : embZ J o (z' - z) ∈ (toRR J).denOf o.modI := by
      rw [embZ_sub]
      have e : embZ J o z' - embZ J o z = (decVec (decFp J.field.p) o.modI.dim y - embZ J o z) -
          GroupIsoSec.CohomAlg3.colMat o.modI.dim B *ᵥ
            (fun c => decVec (decFp J.field.p) (Zc.length + B.length) x (Fin.natAdd _ c)) := by
        rw [← hx]; abel
      rw [e]
      refine sub_mem hz ?_
      show _ ∈ (spanVecs (decFp J.field.p) o.modI.dim B).toAddSubgroup
      rw [Submodule.mem_toAddSubgroup, GroupIsoSec.CohomAlg3.spanVecs_eq_range]
      exact ⟨_, rfl⟩
    exact sub_eq_zero.1 (hinj _ hdiff)

end Crd

end GroupIso.Deg2.Cl
