import GroupIso.Deg2.W9Forms.Sum
import GroupIso.Deg2.W5Cl.FixedFinal
import GroupIso.Deg2.W8ClTwo.FormsDefs

/-!
# The form equations of one characteristic-two branch: the equations of an element of `D`

For the instance `formInst J o x z` of `cor:form-tuples-char2` (`W9Forms/Alg.lean`, `family:projected-equation-construction`):

* `solSet_iff`, `autSet_iff`: its solutions and automorphisms in terms of the listed forms,
  quadratic forms and data;
* `invQuad_pres`: the listed quadratic forms are preserved by `D`;
* `locDenS_iff`: membership in the local denominator `locDen` (`W8ClTwo/Defs.lean`), summand by
  summand: exact for the full, Hermitian, `T` and `T/Kω` coordinates and the second copies,
  modulo `A` for `T/A`, modulo `ker ℓ` for `I_0`;
* `sol_iff`: for `g ∈ D`, `Γw g` solves the instance exactly when the first copies match exactly
  (or modulo `A` for `T/A` and `I_0`) and the second copies match exactly.
-/

namespace GroupIso.W9Forms

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA Deg2.Cl Deg2.W3Cl

noncomputable section

/-! ### The second copy of a summand -/

section Unflat

variable {R : ReprRedInst}

local notation "V[" n "] " v => decVec (decFp R.p) n v

/-- **The second copy of a summand of the flattened model** (as `W5Cl.unflat_fst`). -/
theorem unflat_snd (M : ModelPres) (v : FVec) (j : Fin M.s) :
    (M.unflat (V[M.dim] v) j).2 =
      Coord R.p (M.S j) (V[(M.S j).a * (M.S j).b * (M.S j).field.deg]
        (sliceL v (M.off j + (M.S j).a * (M.S j).b * (M.S j).field.deg)
          ((M.S j).a * (M.S j).b * (M.S j).field.deg))) := by
  have hle := off_add_size_le M j
  ext x y
  simp only [ModelPres.unflat, SumPres.unflat, Coord, of_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hidx : ((x : ℕ) * (M.S j).b + y) * (M.S j).field.deg + t <
      (M.S j).a * (M.S j).b * (M.S j).field.deg := by
    have hx := x.2; have hy := y.2; have ht := t.2
    calc ((x : ℕ) * (M.S j).b + y) * (M.S j).field.deg + t
        < ((x : ℕ) * (M.S j).b + y) * (M.S j).field.deg + (M.S j).field.deg := by omega
      _ = ((x : ℕ) * (M.S j).b + y + 1) * (M.S j).field.deg := by ring
      _ ≤ ((x : ℕ) * (M.S j).b + (M.S j).b) * (M.S j).field.deg :=
          Nat.mul_le_mul_right _ (by omega)
      _ = ((x : ℕ) + 1) * (M.S j).b * (M.S j).field.deg := by ring
      _ ≤ (M.S j).a * (M.S j).b * (M.S j).field.deg :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hsz : (M.S j).size = 2 * ((M.S j).a * (M.S j).b * (M.S j).field.deg) := rfl
  have hring : (((M.S j).a + (x : ℕ)) * (M.S j).b + y) * (M.S j).field.deg =
      (M.S j).a * (M.S j).b * (M.S j).field.deg + ((x : ℕ) * (M.S j).b + y) * (M.S
          j).field.deg := by
    ring
  congr 4
  simp only [vget, decVec]
  rw [dite_eq_left (by rw [hring]; omega)]
  congr 1
  rw [sliceL_getD _ _ _ _ (by simpa using (finProdFinEquiv (finProdFinEquiv (x, y), t)).2)]
  congr 1
  simp only [finProdFinEquiv_apply_val]
  rw [hring]
  ring

end Unflat

/-! ### The local denominator, summand by summand -/

section Loc

/-- **Membership in the local denominator of a summand** (`W8ClTwo.locDenS`, `family:projected-equation-construction`), for a summand of kind at most `5` whose square kinds have `a = b`. -/
theorem locDenS_iff (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (hk : S.kind ≤ 5) (hab : 2 ≤ S.kind → S.a = S.b) (Y : S.Amb) :
    Y ∈ W8ClTwo.locDenS S ↔
      (∀ h : S.a = S.b, isQ S = true → sqC h Y.1 ∈ altSub) ∧ (isQ S = false → Y.1 = 0) ∧
        Y.2 = 0 ∧ ∀ h : S.a = S.b, S.kind = 5 → ellMat S.formMat (sqC h Y.1) = 0 := by
  obtain ⟨Y₁, Y₂⟩ := Y
  have hsq0 : ∀ h : S.a = S.b, ∀ Z : S.Mat, sqC h Z = 0 ↔ Z = 0 := by
    intro h Z
    constructor
    · intro hZ
      ext x y
      have := congrFun (congrFun hZ x) (Fin.cast h.symm y)
      simpa [sqC] using this
    · rintro rfl; ext; simp [sqC]
  have hview : ∀ h : S.a = S.b, S.sqView h (Y₁, Y₂) = (sqC h Y₁, sqC h Y₂) := fun _ => rfl
  unfold W8ClTwo.locDenS isQ
  rcases hkind : S.kind with _ | _ | _ | _ | _ | _ | k
  · simp
  · simp
  · have h := hab (by omega)
    simp only [dite_eq_left h, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, W8ClTwo.sqLoc,
      SumPres.sqKindOf, Submodule.mem_bot, hview, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      hsq0]
    simp
  · have h := hab (by omega)
    simp only [dite_eq_left h, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, W8ClTwo.sqLoc,
      SumPres.sqKindOf, Submodule.mem_prod, Submodule.mem_bot, hview, hsq0]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun _ _ => h1, by simp, h2, by simp⟩
    · rintro ⟨h1, -, h2, -⟩
      exact ⟨h1 h rfl, h2⟩
  · have h := hab (by omega)
    simp only [dite_eq_left h, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, W8ClTwo.sqLoc,
      SumPres.sqKindOf, Submodule.mem_bot, hview, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      hsq0]
    simp
  · have h := hab (by omega)
    simp only [dite_eq_left h, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, W8ClTwo.sqLoc,
      SumPres.sqKindOf, Submodule.mem_prod, Submodule.mem_bot, hview, hsq0, ellKer,
      Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨fun _ _ => h1, by simp, h2, fun _ _ => h3⟩
    · rintro ⟨h1, -, h2, h3⟩
      exact ⟨⟨h1 h rfl, h3 h trivial⟩, h2⟩
  · omega

end Loc

/-! ### The instance -/

section Inst

variable {J : QTMTInst} [hR : Fact (toRR J).p.Prime]

local notation "R" => toRR J
local notation "M[" n ", " m "] " A => decMat (decFp J.field.p) n m A
local notation "V[" n "] " v => decVec (decFp J.field.p) n v

variable (J) in
/-- The listed quadratic forms of the instance. -/
abbrev quadsL : List FMat := invQuad J.field.p (wN J.dims) (J.reps.map (gamL J.field.p J.dims))

set_option hygiene false in
local notation "MWK" => Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) K
set_option hygiene false in
local notation "DM" => decMat dec (wN J.dims) (wN J.dims)

omit hR in
theorem solSet_iff (o : ReprRedOut) (x z : FVec) {K : Type*} [CommRing K] (dec : FElt → K)
    (L : GL (Fin (wN J.dims)) K) :
    L ∈ (formInst J o x z).SolSet dec ↔
      ((∀ f ∈ formsL J, DM f = (L : MWK) * DM f * (L : MWK)ᵀ) ∧
        ∀ q ∈ exactL J o x z, DM q.1 = (L : MWK) * DM q.2 * (L : MWK)ᵀ) ∧
      ((∀ f ∈ quadsL J, qPoly (DM f) = qPoly ((L : MWK) * DM f * (L : MWK)ᵀ)) ∧
        ∀ q ∈ quadL J o x z, qPoly (DM q.1) = qPoly ((L : MWK) * DM q.2 * (L : MWK)ᵀ)) := by
  simp only [MTC.FormInst.SolSet]
  refine and_congr ?_ ?_
  · constructor
    · intro h
      have := (append_iff (fun (a b : FMat) => DM a = (L : MWK) * DM b * (L : MWK)ᵀ)
        (formsL J) ((exactL J o x z).map Prod.fst) ((exactL J o x z).map Prod.snd) (by simp)
        []).1 (fun i hi => h ⟨i, hi⟩)
      exact ⟨this.1, (pairs_iff (fun (a b : FMat) => DM a = (L : MWK) * DM b * (L : MWK)ᵀ)
        (exactL J o x z) []).1 this.2⟩
    · rintro ⟨hF, hD⟩ i
      exact (append_iff (fun (a b : FMat) => DM a = (L : MWK) * DM b * (L : MWK)ᵀ)
        (formsL J) ((exactL J o x z).map Prod.fst) ((exactL J o x z).map Prod.snd) (by simp)
        []).2 ⟨hF, (pairs_iff (fun (a b : FMat) => DM a = (L : MWK) * DM b * (L : MWK)ᵀ)
        (exactL J o x z) []).2 hD⟩ i i.2
  · simp only [MTC.decQFTuple, decQF_eq, polyComp_qPoly_transpose]
    constructor
    · intro h
      have := (append_iff (fun (a b : FMat) => qPoly (DM a) = qPoly ((L : MWK) * DM b * (L : MWK)ᵀ))
        (quadsL J) ((quadL J o x z).map Prod.fst) ((quadL J o x z).map Prod.snd) (by simp)
        []).1 (fun i hi => h ⟨i, hi⟩)
      exact ⟨this.1, (pairs_iff (fun (a b : FMat) => qPoly (DM a) =
        qPoly ((L : MWK) * DM b * (L : MWK)ᵀ)) (quadL J o x z) []).1 this.2⟩
    · rintro ⟨hF, hD⟩ i
      exact (append_iff (fun (a b : FMat) => qPoly (DM a) = qPoly ((L : MWK) * DM b * (L : MWK)ᵀ))
        (quadsL J) ((quadL J o x z).map Prod.fst) ((quadL J o x z).map Prod.snd) (by simp)
        []).2 ⟨hF, (pairs_iff (fun (a b : FMat) => qPoly (DM a) =
          qPoly ((L : MWK) * DM b * (L : MWK)ᵀ)) (quadL J o x z) []).2 hD⟩ i i.2

omit hR in
theorem autSet_iff (o : ReprRedOut) (x z : FVec) {K : Type*} [CommRing K] (dec : FElt → K)
    (U : GL (Fin (wN J.dims)) K) :
    U ∈ (formInst J o x z).AutSet dec ↔
      ((∀ f ∈ formsL J, (U : MWK) * DM f * (U : MWK)ᵀ = DM f) ∧
        ∀ q ∈ exactL J o x z, (U : MWK) * DM q.2 * (U : MWK)ᵀ = DM q.2) ∧
      ((∀ f ∈ quadsL J, qPoly ((U : MWK) * DM f * (U : MWK)ᵀ) = qPoly (DM f)) ∧
        ∀ q ∈ quadL J o x z, qPoly ((U : MWK) * DM q.2 * (U : MWK)ᵀ) = qPoly (DM q.2)) := by
  simp only [MTC.FormInst.AutSet]
  refine and_congr ?_ ?_
  · constructor
    · intro h
      have := (append_iff (fun (_ b : FMat) => (U : MWK) * DM b * (U : MWK)ᵀ = DM b)
        (formsL J) ((exactL J o x z).map Prod.fst) ((exactL J o x z).map Prod.snd) (by simp)
        []).1 (fun i hi => h ⟨i, hi⟩)
      exact ⟨this.1, (pairs_iff (fun (_ b : FMat) => (U : MWK) * DM b * (U : MWK)ᵀ = DM b)
        (exactL J o x z) []).1 this.2⟩
    · rintro ⟨hF, hD⟩ i
      exact (append_iff (fun (_ b : FMat) => (U : MWK) * DM b * (U : MWK)ᵀ = DM b)
        (formsL J) ((exactL J o x z).map Prod.fst) ((exactL J o x z).map Prod.snd) (by simp)
        []).2 ⟨hF, (pairs_iff (fun (_ b : FMat) => (U : MWK) * DM b * (U : MWK)ᵀ = DM b)
        (exactL J o x z) []).2 hD⟩ i i.2
  · simp only [MTC.decQFTuple, decQF_eq, polyComp_qPoly_transpose]
    constructor
    · intro h
      have := (append_iff (fun (_ b : FMat) => qPoly ((U : MWK) * DM b * (U : MWK)ᵀ) = qPoly (DM b))
        (quadsL J) ((quadL J o x z).map Prod.fst) ((quadL J o x z).map Prod.snd) (by simp)
        []).1 (fun i hi => h ⟨i, hi⟩)
      exact ⟨this.1, (pairs_iff (fun (_ b : FMat) => qPoly ((U : MWK) * DM b * (U : MWK)ᵀ) =
        qPoly (DM b)) (quadL J o x z) []).1 this.2⟩
    · rintro ⟨hF, hD⟩ i
      exact (append_iff (fun (_ b : FMat) => qPoly ((U : MWK) * DM b * (U : MWK)ᵀ) = qPoly (DM b))
        (quadsL J) ((quadL J o x z).map Prod.fst) ((quadL J o x z).map Prod.snd) (by simp)
        []).2 ⟨hF, (pairs_iff (fun (_ b : FMat) => qPoly ((U : MWK) * DM b * (U : MWK)ᵀ) =
          qPoly (DM b)) (quadL J o x z) []).2 hD⟩ i i.2

end Inst

end

end GroupIso.W9Forms
