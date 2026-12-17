import GroupIso.Deg2.W6R4.DualCoords
import GroupIso.Deg2.W6R4.Pieces

/-!
# Step L2: the coordinates of the argument spaces

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`), `thm:large-component` and `matrix:local-structural-input-its-construction` (natural
coordinates), `def:explicit-classical-central-product` and `sec:deg2-classical` (the coordinates of the argument spaces). In the setting of
`Deg2/W6R4/Setup.lean`: for the argument space `X_k` of a label `(j, δ)` (`lbk k = k`), the
coordinate matrix `lcoordOf k` gives bijective coordinates in which `h ∈ H` acts by
`natRep δ (ψ_j h)` (`lab_coords`), where `ψ_j : H → G_j` is the representation of `factor_spec`
(`PsiOK`). Consequently the action of `h` on any natural module is determined by the `ψ_j h`
(`N_eq_of_psi`, `N_eq_one`). Not a numbered environment; all proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.R2bIndex GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.W4Bridge Matrix

namespace Setup

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt} {ordA : PermGrp → ℕ}
  (s : Setup memb ordA R φ)

/-- The properties of the representation `ψ` of `H` on a classical factor `F` from
`factor_spec`, with natural coordinates on the representative `X_r`. -/
def PsiOK (F : ClassicalFactor) (r : ℕ) (ψ : φ.1.H →* GL (Fin F.n) F.K) : Prop :=
  (∀ h, ψ h ∈ F.group) ∧ (∀ t ∈ F.group, ∃ h, ψ h = t) ∧
  Function.Bijective (F.coordMap (natE (xOf memb φ) r) :
    (Fin (ndk (xOf memb φ) r) → ZMod R.p) → Fin F.n → F.K) ∧
  (∀ h v, F.coordMap (natE (xOf memb φ) r) (s.N r h *ᵥ v) =
    (ψ h : Matrix (Fin F.n) (Fin F.n) F.K) *ᵥ F.coordMap (natE (xOf memb φ) r) v) ∧
  ∀ (g : ℕ) (hg : g < φ.1.gens.length) (σ : Equiv.Perm (Fin φ.1.m))
    (hσ : PermRep φ.1.m φ.1.gens[g] σ),
    decMat F.field.dec F.n F.n (F.gens.getD g []) = (ψ (genH φ hg hσ) : Matrix _ _ _)

include s

/-- **The coordinates of an argument space.** -/
theorem lab_coords (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ))
    (hlk : lbk ordA (xOf memb φ) k = k) (F : ClassicalFactor)
    (hF : facOf ordA (xOf memb φ) (jOf ordA (xOf memb φ) k) = F) (hFv : F.Valid)
    (hFs : F.Stable) (hFp : F.field.p = R.p) (ψ : φ.1.H →* GL (Fin F.n) F.K)
    (hψ : s.PsiOK F (repJ ordA (xOf memb φ) (jOf ordA (xOf memb φ) k)) ψ) :
    Function.Bijective (F.coordMap (lcoordOf ordA (xOf memb φ) k) :
      (Fin (ndk (xOf memb φ) k) → ZMod R.p) → Fin F.n → F.K) ∧
    ∀ h v, F.coordMap (lcoordOf ordA (xOf memb φ) k) (s.N k h *ᵥ v) =
      natRep (labB ordA (xOf memb φ) k).2 (ψ h) *ᵥ F.coordMap (lcoordOf ordA (xOf memb φ) k) v := by
  have hrJ := (s.jOf_facts B hk).2.1
  rw [hrJ] at hψ
  obtain ⟨-, hsurj, hbij, hint, hgen⟩ := hψ
  cases hδ : (labB ordA (xOf memb φ) k).2
  · -- natural label: the representative, with natural coordinates
    have hr : repOf ordA (xOf memb φ) k = k := by rw [← s.lbk_nat B hk hδ, hlk]
    have hl : lcoordOf ordA (xOf memb φ) k = natE (xOf memb φ) k := by
      unfold lcoordOf; rw [hδ]; rfl
    rw [hr] at hbij hint
    rw [hl]
    exact ⟨hbij, fun h v => by rw [hint, natRep_apply]; rfl⟩
  · -- dual label: the dual coordinates
    have hn : isNat ordA (xOf memb φ) k = false := by
      have : (labB ordA (xOf memb φ) k).2 = !isNat ordA (xOf memb φ) k := rfl
      rw [hδ] at this
      revert this
      cases isNat ordA (xOf memb φ) k <;> simp
    have hl : lcoordOf ordA (xOf memb φ) k = dualE ordA (xOf memb φ) k := by
      unfold lcoordOf; rw [hδ]; rfl
    rw [hl]
    obtain ⟨h1, h2⟩ := s.dualE_spec B hk hn F hF hFv hFs hFp ψ hsurj hgen _ hbij hint
    exact ⟨h1, fun h v => by rw [h2, natRep_apply]; rfl⟩

/-- **The action on an argument space is determined by `ψ`.** -/
theorem N_eq_of_psi (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ))
    (hlk : lbk ordA (xOf memb φ) k = k) (F : ClassicalFactor)
    (hF : facOf ordA (xOf memb φ) (jOf ordA (xOf memb φ) k) = F) (hFv : F.Valid)
    (hFs : F.Stable) (hFp : F.field.p = R.p) (ψ : φ.1.H →* GL (Fin F.n) F.K)
    (hψ : s.PsiOK F (repJ ordA (xOf memb φ) (jOf ordA (xOf memb φ) k)) ψ) {h h' : φ.1.H}
    (hh : ψ h = ψ h') : s.N k h = s.N k h' := by
  obtain ⟨hbij, hint⟩ := s.lab_coords B hk hlk F hF hFv hFs hFp ψ hψ
  refine Matrix.ext_of_mulVec_single fun j => hbij.1 ?_
  rw [hint, hint, hh]

/-- An element acting trivially on the argument space of the label of `k` acts trivially on
`X_k`. -/
theorem N_eq_one (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ)) {h : φ.1.H}
    (hl : s.N (lbk ordA (xOf memb φ) k) h = 1) : s.N k h = 1 := by
  obtain ⟨hY, hbij⟩ := s.yOf_spec B hk
  have e := hY h
  rw [hl, Matrix.mul_one] at e
  refine Matrix.ext_of_mulVec_single fun j => ?_
  obtain ⟨w, hw⟩ := hbij.2 (Pi.single j 1)
  have hw' : Ymat (memb := memb) (R := R) (φ := φ) (ordA := ordA) k *ᵥ w = Pi.single j 1 := hw
  rw [← hw', Matrix.mulVec_mulVec, e, Matrix.one_mulVec]

end Setup

end GroupIso.W6R4
