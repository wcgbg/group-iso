import GroupIso.Deg2.R4.CoreGens
import GroupIso.Deg2.R4b.InstLin

/-!
# Step L2: the specification of the classical instance of a core call

`quadratic:step-classical` (Step L2 of `quadratic:completion`) and `transport:quadratic-terminal` (proof of
`transport:quadratic-terminal`). Not a numbered environment.

The joint action `fullImage` of a call on its factor modules and the specification `InstMats` of
the algorithmic sub-step `GroupIso.Deg2.W3R4.classical_instance_mats`, with two lemmas on
`fullImage`. Moved here, unchanged, from `Deg2/R4b/ReduceBack.lean` (wave 5), so that the proof of
`classical_instance_mats` (`Deg2/R4b/W5Spec.lean`) can state its conclusion.
-/

namespace GroupIso.Deg2.W3R4

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b Matrix

section Defs

variable (R : RootPar)

/-- The joint action of the group of a call on all its factor modules. -/
noncomputable def fullImage (φ : CallSt)
    (ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)) :
    φ.1.H →* ActTgt R φ :=
  MonoidHom.pi fun i => (ρ i).toHomUnits

end Defs

section Mats

variable (R : RootPar)

/-- **The specification of `classical_instance_mats`**: as `InstData`, except that the lifts and
their translations are not part of the output. The output `o = (I, Xs, T)` lists, for each
generator `g_k` of the instance group, the block-diagonal matrix `Xs[k]` on the direct sum of
the factor modules of `φ` of its image `μ(g_k)`; `L_I(g_k) T = T L(h)` for every `h` in the
group of `φ` with `θ(h) = μ(g_k)`; the listed translations of `I` are arbitrary well-formed
vectors, for instance none (they are replaced by `instOf`). -/
structure InstMats (φ : CallSt) (o : ClassicalQTMTInst × List FMat × FMat) : Prop where
  pre : W4R4.ClassicalPre o.1
  field_p : o.1.qtmt.field.p = R.p
  len : o.2.1.length = o.1.qtmt.gens.length
  lin : ∀ ρ, φ.1.RepOK (decFp R.p) ρ → ∃ μ : o.1.qtmt.H →* ActTgt R φ,
    (∀ (k : ℕ) (hk : k < o.1.qtmt.gens.length) (σ : Equiv.Perm (Fin o.1.qtmt.m))
        (hσ : PermRep o.1.qtmt.m o.1.qtmt.gens[k] σ),
      decMat (decFp R.p) (dimSum φ.1.dims) (dimSum φ.1.dims) (o.2.1.getD k []) =
        bdMat R.p φ.1 (actFam R φ (μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩))) ∧
    μ.range = (fullImage R φ ρ).range ∧
    Function.Injective (decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2).mulVec ∧
    o.1.qtmt.Nsp (decFp R.p) =
      (φ.1.Nsp (decFp R.p)).map (Matrix.toLin' (decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2)) ∧
    o.1.qtmt.Psp (decFp R.p) =
      (φ.1.Psp (decFp R.p)).map (Matrix.toLin' (decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2)) ∧
    decVec (decFp R.p) o.1.qtmt.D o.1.qtmt.x -
        decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2 *ᵥ decVec (decFp R.p) φ.1.D φ.1.x ∈
      o.1.qtmt.Psp (decFp R.p) ∧
    decVec (decFp R.p) o.1.qtmt.D o.1.qtmt.y -
        decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2 *ᵥ decVec (decFp R.p) φ.1.D φ.1.y ∈
      o.1.qtmt.Psp (decFp R.p) ∧
    ∀ ρI, o.1.qtmt.RepOK (decFp R.p) ρI → ∀ (k : ℕ) (hk : k < o.1.qtmt.gens.length)
      (σ : Equiv.Perm (Fin o.1.qtmt.m)) (hσ : PermRep o.1.qtmt.m o.1.qtmt.gens[k] σ)
      (h : φ.1.H), fullImage R φ ρ h = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ →
      o.1.qtmt.L ρI ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ *
          decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2 =
        decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2 * φ.1.L ρ h

variable {R} {φ : CallSt}

/-- The factor matrices of the image of an element of the group of a call. -/
theorem actFam_fullImage
    (ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)) (h : φ.1.H) :
    actFam R φ (fullImage R φ ρ h) = fun i => ρ i h := by
  funext i
  unfold actFam
  split_ifs with hi
  · simp [fullImage]
  · exact matrix_subsingleton' (d_eq_zero_of_ge hi) _ _

/-- Elements with the same factor matrices have the same image. -/
theorem fullImage_congr
    {ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)} {g h : φ.1.H}
    (he : ∀ i, ρ i g = ρ i h) : fullImage R φ ρ g = fullImage R φ ρ h := by
  funext i
  exact Units.ext (by simp [fullImage, he])

end Mats

end GroupIso.Deg2.W3R4
