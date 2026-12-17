import GroupIso.ThreeTensor.Alg3.PairingInstMath
import GroupIso.ThreeTensor.Alg3.PairingField

/-!
# Transport modulo pairing insertions: the generators of `Γ_in`

The listed generator triples of the augmented instance (`cubic:pairing-transport`) decode to the
matrices of `δ(s)` for the generators `s` of `H` (`decode_tripD`) and of the shears `σ(r)` for
the computed spanning vectors `r` of `R` (`decode_tripS`).
-/

namespace GroupIso.ThreeTensor.Alg3

open Matrix GroupIso.GroupIsoSec.CohomAlg2

section Generic

variable {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]

/-- **The code of `δ(s)` at position `i`** decodes to `X_i(s) ⊕ Y_i(s)`, the contragredients of
`ρ_i(s)` and of the induced action on the forms, when the listed matrices are those of `s`. -/
theorem decode_codeD (dims : List ℕ) (bas : List FVec) (R : List FMat) (i : ℕ)
    (ρi : H →* Matrix (Fin (dd dims i)) (Fin (dd dims i)) (ZMod p))
    (ρj : H →* Matrix (Fin (dd dims (fj i))) (Fin (dd dims (fj i))) (ZMod p))
    (ρk : H →* Matrix (Fin (dd dims (fk i))) (Fin (dd dims (fk i))) (ZMod p))
    (hli : LinearIndependent (ZMod p) (basForm (p := p) (dd dims (fj i)) (dd dims (fk i)) bas))
    (hinv : ∀ h l, contra ρj h * basForm (dd dims (fj i)) (dd dims (fk i)) bas l *
      (contra ρk h)ᵀ ∈ Submodule.span (ZMod p)
        (Set.range (basForm (p := p) (dd dims (fj i)) (dd dims (fk i)) bas)))
    (s : H) (hRi : decMat (decFp p) (dd dims i) (dd dims i) (R.getD i []) = ρi s)
    (hRj : decMat (decFp p) (dd dims (fj i)) (dd dims (fj i)) (R.getD (fj i) []) = ρj s)
    (hRk : decMat (decFp p) (dd dims (fk i)) (dd dims (fk i)) (R.getD (fk i) []) = ρk s) :
    decMat (decFp p) (dd dims i + bas.length) (dd dims i + bas.length) (codeDL p dims bas R i) =
      blockSum (contra ρi s) (contra (formHom (contra ρj) (contra ρk) hli hinv) s) := by
  rw [decMat_codeDL]
  congr 1
  · rw [decMat_matInvP (dd dims i) _ (B := ρi s⁻¹) (by rw [hRi]; exact rho_mul_inv ρi s), hRi,
      rho_inv_eq, contra_apply]
  · rw [coordLs_eq dims bas R i hli (formHom (contra ρj) (contra ρk) hli hinv s⁻¹)]
    · rfl
    · intro l
      rw [formHom_spec, hRj, hRk, contra_apply, contra_apply, inv_inv, Matrix.transpose_transpose]

end Generic

section Inst

variable {I : PairingInst} [hp : Fact I.p.Prime]
  (rp : (i : ℕ) → I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) (ZMod I.p))
  (hI : I.Valid) (hrp : I.base.RepOK (decFp I.p) rp)

include hI hrp in
theorem rp_gen {j : ℕ} (hj : j < I.base.gens.length) {σ : Equiv.Perm (Fin I.base.m)}
    (hσ : PermRep I.base.m I.base.gens[j] σ) {i : ℕ} (hi : i < I.base.dims.length) :
    rp i ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
      decMat (decFp I.p) (I.base.d i) (I.base.d i) ((I.base.reps.getD j []).getD i []) := by
  refine (hrp i hi j hj σ hσ).trans ?_
  have hj' : j < I.base.reps.length := by rw [hI.base.2.2.reps_len]; exact hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
    List.getD_eq_getElem _ _ hj']

omit hp in
theorem three_le (hI : I.Valid) : ∀ i < 3, i < I.base.dims.length := fun i hi => by
  have := hI.three; omega

include hI hrp in
/-- **The generator triple of `δ(s)` decodes to `δ(s)`** (`cubic:pairing-transport`). -/
theorem decode_tripD {j : ℕ} (hj : j < I.base.gens.length) {σ : Equiv.Perm (Fin I.base.m)}
    (hσ : PermRep I.base.m I.base.gens[j] σ) :
    let s : I.base.H := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩
    decMat (decFp I.p) (I.d 0 + (Bs I 0).length) (I.d 0 + (Bs I 0).length)
        (codeDL I.p I.base.dims (Bs I 0) (I.base.reps.getD j []) 0) = (δI I rp hI hrp s).1.val ∧
      decMat (decFp I.p) (I.d 1 + (Bs I 1).length) (I.d 1 + (Bs I 1).length)
        (codeDL I.p I.base.dims (Bs I 1) (I.base.reps.getD j []) 1) = (δI I rp hI hrp s).2.1.val ∧
      decMat (decFp I.p) (I.d 2 + (Bs I 2).length) (I.d 2 + (Bs I 2).length)
        (codeDL I.p I.base.dims (Bs I 2) (I.base.reps.getD j []) 2) =
          (δI I rp hI hrp s).2.2.val := by
  intro s
  have h3 := three_le hI
  refine ⟨?_, ?_, ?_⟩
  · exact decode_codeD I.base.dims (Bs I 0) _ 0 (rp 0) (rp 1) (rp 2) (li₀ I) (hinv₀ I rp hI hrp) s
      (rp_gen rp hI hrp hj hσ (h3 0 (by decide))).symm
      (rp_gen rp hI hrp hj hσ (h3 1 (by decide))).symm
      (rp_gen rp hI hrp hj hσ (h3 2 (by decide))).symm
  · exact decode_codeD I.base.dims (Bs I 1) _ 1 (rp 1) (rp 0) (rp 2) (li₁ I) (hinv₁ I rp hI hrp) s
      (rp_gen rp hI hrp hj hσ (h3 1 (by decide))).symm
      (rp_gen rp hI hrp hj hσ (h3 0 (by decide))).symm
      (rp_gen rp hI hrp hj hσ (h3 2 (by decide))).symm
  · exact decode_codeD I.base.dims (Bs I 2) _ 2 (rp 2) (rp 0) (rp 1) (li₂ I) (hinv₂ I rp hI hrp) s
      (rp_gen rp hI hrp hj hσ (h3 2 (by decide))).symm
      (rp_gen rp hI hrp hj hσ (h3 0 (by decide))).symm
      (rp_gen rp hI hrp hj hσ (h3 1 (by decide))).symm

/-- The insertion data of a computed spanning vector of `R`. -/
abbrev insI (e : FVec) := insOf (p := I.p) I.base.dims (Bs I 0) (Bs I 1) (Bs I 2) e

/-- **The generator triple of a shear decodes to `σ(r)`** (`cubic:pairing-transport`). -/
theorem decode_tripS (e : FVec) :
    decMat (decFp I.p) (I.d 0 + (Bs I 0).length) (I.d 0 + (Bs I 0).length)
        (codeSL I.p I.base.dims (lens (basesL I)) e 0) = (sigma (insI (I := I) e)).1.val ∧
      decMat (decFp I.p) (I.d 1 + (Bs I 1).length) (I.d 1 + (Bs I 1).length)
        (codeSL I.p I.base.dims (lens (basesL I)) e 1) = (sigma (insI (I := I) e)).2.1.val ∧
      decMat (decFp I.p) (I.d 2 + (Bs I 2).length) (I.d 2 + (Bs I 2).length)
        (codeSL I.p I.base.dims (lens (basesL I)) e 2) = (sigma (insI (I := I) e)).2.2.val :=
  ⟨decMat_codeSL I.base.dims (lens (basesL I)) e 0, decMat_codeSL I.base.dims (lens (basesL I)) e 1,
    decMat_codeSL I.base.dims (lens (basesL I)) e 2⟩

end Inst

end GroupIso.ThreeTensor.Alg3
